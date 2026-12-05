"""Claim ledger: every claim with its query, data hash, Lean proof and status."""
from __future__ import annotations

import os
import pathlib

import duckdb

from .data import ROOT

DB = pathlib.Path(os.environ.get("GAIA_LEDGER", ROOT / "ledger" / "claims.duckdb"))

SCHEMA = """
CREATE TABLE IF NOT EXISTS claims (
    claim_id        VARCHAR PRIMARY KEY,
    created_utc     TIMESTAMP DEFAULT now(),
    kind            VARCHAR,
    source_id       BIGINT,
    statement       VARCHAR,
    assumptions     VARCHAR,
    data_name       VARCHAR,
    data_sha256     VARCHAR,
    data_source     VARCHAR,
    query           VARCHAR,
    lean_file       VARCHAR,
    lean_theorem    VARCHAR,
    lean_file_sha256 VARCHAR,
    checker         VARCHAR,
    status          VARCHAR,   -- certified | rejected | skipped
    python_agrees   BOOLEAN,
    f_estimate      DOUBLE
)
"""


# Human-readable parameter set of a claim, derived from its statement (works for old rows too)
PARAMS_SQL = ("concat(CASE WHEN statement LIKE 'Closest approach%' "
              "THEN 'flyby step=' || coalesce(nullif(regexp_extract(statement, 'on a ([0-9.]+) pc grid', 1), ''), '?') "
              "WHEN statement LIKE 'Sensitivity:%' "
              "THEN 'scan ' || regexp_extract(statement, 'with ([a-z0-9_]+) set', 1) "
              "WHEN statement LIKE 'Largest certified%' "
              "THEN 'max-bound step=' || regexp_extract(statement, 'on a ([0-9.]+) Msun grid', 1) "
              "WHEN statement LIKE 'Companion is not one or two%' THEN 'two-star' || "
              "CASE WHEN statement LIKE '%light floor%' THEN ' floor' ELSE '' END || coalesce(' ref=' || "
              "nullif(regexp_extract(statement, 'reference mass ([0-9.]+) Msun', 1), ''), '') "
              "ELSE 'T=' || regexp_extract(statement, '> ([0-9/.]+) Msun', 1) END, "
              "' k=', regexp_extract(statement, 'at ([0-9.]+)-sigma', 1), "
              "coalesce(' zp=' || nullif(regexp_extract(statement, 'allowance ([0-9.]+) mas', 1), ''), ''), "
              "CASE WHEN statement LIKE '%luminous companion%' THEN ' lum' ELSE '' END, "
              "CASE WHEN statement LIKE '%primary-mass range widened%' THEN ' m1k' ELSE '' END, "
              "CASE WHEN statement LIKE '%catalogue correlations%' THEN ' corr' ELSE '' END, "
              "CASE WHEN statement LIKE '%spectroscopic mass function%' THEN ' spec' ELSE '' END)")


def connect():
    DB.parent.mkdir(exist_ok=True)
    con = duckdb.connect(str(DB))
    con.execute(SCHEMA)
    try:
        con.execute("ALTER TABLE claims ADD COLUMN IF NOT EXISTS caveats VARCHAR")
        con.execute("ALTER TABLE claims ADD COLUMN IF NOT EXISTS bound DOUBLE")
    except duckdb.Error:  # read-only connection on an old ledger: column added on next write
        pass
    return con


def record(rows: list[dict]) -> None:
    if not rows:
        return
    con = connect()
    cols = list(rows[0].keys())
    con.executemany(
        f"INSERT OR REPLACE INTO claims ({', '.join(cols)}) VALUES ({', '.join('?' * len(cols))})",
        [[r[c] for c in cols] for r in rows],
    )
    con.close()


def show(status: str | None = None, limit: int = 50):
    con = connect()
    q = ("SELECT source_id, status, round(f_estimate, 2) AS f_est, statement, data_name, "
         "substr(data_sha256, 1, 12) AS data_sha, lean_theorem FROM claims")
    params = []
    if status:
        q += " WHERE status = ?"
        params.append(status)
    q += " ORDER BY created_utc DESC, source_id LIMIT ?"
    params.append(limit)
    df = con.execute(q, params).df()
    con.close()
    return df
