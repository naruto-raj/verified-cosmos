"""Run log: every run and its stages are written to ledger/events.sqlite.

SQLite in WAL mode, so a run can be followed while it writes.
"""
from __future__ import annotations

import json
import os
import sqlite3
import time
from contextlib import contextmanager

from .data import ROOT

DB = __import__("pathlib").Path(os.environ.get("GAIA_EVENTS", ROOT / "ledger" / "events.sqlite"))

SCHEMA = """
CREATE TABLE IF NOT EXISTS runs (
    id       INTEGER PRIMARY KEY AUTOINCREMENT,
    kind     TEXT,          -- fetch | certify
    dataset  TEXT,
    params   TEXT,          -- JSON
    status   TEXT,          -- running | ok | failed
    started  REAL,
    ended    REAL,
    summary  TEXT           -- JSON
);
CREATE TABLE IF NOT EXISTS events (
    id      INTEGER PRIMARY KEY AUTOINCREMENT,
    ts      REAL,
    lane    TEXT,           -- run
    run_id  INTEGER,
    stage   TEXT,
    type    TEXT,           -- run_start | stage_start | progress | stage_done | run_end
    payload TEXT            -- JSON
);
CREATE INDEX IF NOT EXISTS ev_run ON events(run_id);
"""


def connect() -> sqlite3.Connection:
    DB.parent.mkdir(exist_ok=True)
    con = sqlite3.connect(str(DB), timeout=15, isolation_level=None)
    con.execute("PRAGMA journal_mode=WAL")
    con.executescript(SCHEMA)
    try:
        con.execute("ALTER TABLE runs ADD COLUMN pid INTEGER")
    except sqlite3.OperationalError:
        pass  # already there
    return con


STALE_S = 1200  # no pid recorded and no event for 20 min -> assume the process died


def _alive(pid: int) -> bool:
    try:
        os.kill(pid, 0)
        return True
    except ProcessLookupError:
        return False
    except PermissionError:
        return True


def reap(con: sqlite3.Connection | None = None) -> int:
    """Mark runs whose process is gone as 'interrupted' so they don't show as running forever."""
    own = con is None
    con = con or connect()
    n = 0
    for rid, pid in con.execute("SELECT id, pid FROM runs WHERE status='running'").fetchall():
        last = con.execute("SELECT max(ts) FROM events WHERE run_id=?", (rid,)).fetchone()[0] or 0
        dead = (not _alive(pid)) if pid else (time.time() - last > STALE_S)
        if dead:
            con.execute("UPDATE runs SET status='interrupted', ended=?, summary=? WHERE id=?",
                        (last or time.time(), json.dumps({"error": "process ended before the run finished"}), rid))
            con.execute("INSERT INTO events (ts, lane, run_id, stage, type, payload) VALUES (?,?,?,?,?,?)",
                        (time.time(), "run", rid, None, "run_end", json.dumps({"status": "interrupted"})))
            n += 1
    if own:
        con.close()
    return n


def emit(lane: str, type_: str, run_id: int | None = None, stage: str | None = None, **payload) -> None:
    con = connect()
    con.execute("INSERT INTO events (ts, lane, run_id, stage, type, payload) VALUES (?,?,?,?,?,?)",
                (time.time(), lane, run_id, stage, type_, json.dumps(payload, default=str)))
    con.close()


class Run:
    STAGES = {"fetch": ["probe", "query", "snapshot"],
              "certify": ["load", "bound", "lean", "xcheck", "ledger"],
              "prove": ["build", "axioms"],
              "max_bound": ["load", "bound", "lean", "xcheck", "ledger"]}

    def __init__(self, kind: str, dataset: str, params: dict):
        self.kind, self.dataset, self.params = kind, dataset, params
        con = connect()
        reap(con)
        cur = con.execute("INSERT INTO runs (kind, dataset, params, status, started, pid) VALUES (?,?,?,?,?,?)",
                          (kind, dataset, json.dumps(params, default=str), "running", time.time(), os.getpid()))
        self.id = cur.lastrowid
        con.close()
        emit("run", "run_start", self.id, kind=kind, dataset=dataset, params=params,
             stages=self.STAGES.get(kind, []))

    def start(self, stage: str, total: int | None = None, **info):
        emit("run", "stage_start", self.id, stage, total=total, **info)

    def progress(self, stage: str, done: int, total: int | None = None, **counts):
        emit("run", "progress", self.id, stage, done=done, total=total, **counts)

    def done(self, stage: str, **counts):
        emit("run", "stage_done", self.id, stage, **counts)

    def finish(self, status: str, summary: dict):
        self.finished = True
        con = connect()
        con.execute("UPDATE runs SET status=?, ended=?, summary=? WHERE id=?",
                    (status, time.time(), json.dumps(summary, default=str), self.id))
        con.close()
        emit("run", "run_end", self.id, status=status, summary=summary)


@contextmanager
def run(kind: str, dataset: str, params: dict):
    r = Run(kind, dataset, params)
    r.summary = {}
    try:
        yield r
    except Exception as e:  # noqa: BLE001
        r.finish("failed", {**r.summary, "error": f"{type(e).__name__}: {e}"[:500]})
        raise
    else:
        if not getattr(r, "finished", False):
            r.finish("ok", r.summary)
