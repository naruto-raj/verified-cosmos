"""Build and audit the Lean proofs on the host that holds the Mathlib cache.

`audit()` compiles lean/physics with `lake build`, then elaborates each GaiaPhysics file to collect
`#print axioms` output. A theorem counts as proved only if its axioms are a subset of Lean's three
standard ones; `sorryAx` (or anything else) is reported as open. Fail-closed: no axiom line → unknown.
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import threading
import subprocess
import time

from concurrent.futures import ThreadPoolExecutor, as_completed

from . import events
from .certify import lean_env
from .data import ROOT

LEAN = ROOT / "lean"
PHYS = LEAN / "physics"
STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AX_DEP = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")
AX_NONE = re.compile(r"'([^']+)' does not depend on any axioms")
WORKERS = int(os.environ.get("GAIA_PROVE_WORKERS", min(4, os.cpu_count() or 2)))
CACHE = ROOT / "ledger" / "prove_cache.json"
IMPORT = re.compile(r"^import\s+(\S+)", re.M)


def _local_file(mod: str):
    """Map a module name to a local source file (GaiaPhysics.* or GaiaCore.*); None for Mathlib etc."""
    if mod.startswith("GaiaPhysics"):
        f = PHYS / (mod.replace(".", "/") + ".lean")
    elif mod.startswith("GaiaCore"):
        f = LEAN / "core" / (mod.replace(".", "/") + ".lean")
    else:
        return None
    return f if f.exists() else None


def _key(rel: str) -> str:
    """Hash of the file, its local transitive imports, the toolchain and the dependency manifest:
    unchanged key means Lean would see exactly the same input."""
    h, seen, stack = hashlib.sha256(), set(), [PHYS / rel]
    for extra in (PHYS / "lean-toolchain", PHYS / "lake-manifest.json"):
        if extra.exists():
            h.update(extra.read_bytes())
    while stack:
        f = stack.pop()
        if f in seen:
            continue
        seen.add(f)
        txt = f.read_text()
        h.update(str(f.relative_to(LEAN)).encode() + b"\0" + txt.encode())
        for mod in IMPORT.findall(txt):
            g = _local_file(mod)
            if g is None and mod == "GaiaCore":
                g = LEAN / "core" / "GaiaCore.lean"
            if g is not None and g.exists():
                stack.append(g)
    return h.hexdigest()


def _load_cache() -> dict:
    try:
        return json.loads(CACHE.read_text())
    except Exception:  # noqa: BLE001
        return {}


def _save_cache(c: dict) -> None:
    CACHE.write_text(json.dumps(c, indent=1))


ERR = re.compile(r"^(.*?):(\d+):(\d+): error")


def _errors(text: str, limit: int = 25) -> list[str]:
    lines, out = text.splitlines(), []
    for i, ln in enumerate(lines):
        if ERR.search(ln) or ln.lstrip().startswith("error:"):
            out.append("\n".join(lines[i:i + 8]))
            if len(out) >= limit:
                break
    return out


def _axioms(text: str) -> dict[str, dict]:
    res = {}
    for m in AX_NONE.finditer(text):
        res[m.group(1)] = {"axioms": [], "status": "proved"}
    for m in AX_DEP.finditer(text):
        ax = [a.strip() for a in m.group(2).split(",") if a.strip()]
        st = "open (sorry)" if "sorryAx" in ax else ("proved" if set(ax) <= STD_AXIOMS else "extra axioms")
        res[m.group(1)] = {"axioms": ax, "status": st}
    return res


def _audit(files: list[str] | None = None, timeout_s: int = 1800) -> dict:
    env = lean_env()
    with events.run("prove", "lean/physics", {"files": files or "all"}) as r:
        r.start("build")
        t0 = time.time()
        p = subprocess.run(["lake", "build"], cwd=PHYS, capture_output=True, text=True, env=env,
                           timeout=timeout_s)
        build_txt = p.stdout + p.stderr
        out = {"build_ok": p.returncode == 0, "build_s": round(time.time() - t0, 1),
               "errors": _errors(build_txt)}
        r.done("build", ok=out["build_ok"], errors=len(out["errors"]))
        if not out["build_ok"]:
            out["build_tail"] = build_txt[-3000:]
            r.finish("failed", {"errors": len(out["errors"])})
            return out
        targets = files or sorted(str(f.relative_to(PHYS)) for f in (PHYS / "GaiaPhysics").glob("*.lean"))
        cache = _load_cache()
        keys = {rel: _key(rel) for rel in targets}
        todo = [rel for rel in targets if cache.get(rel, {}).get("key") != keys[rel]]
        r.start("axioms", total=len(targets), cached=len(targets) - len(todo))
        thms, errs, done = {}, [], 0

        def one(rel):
            q = subprocess.run(["lake", "env", "lean", rel], cwd=PHYS, capture_output=True, text=True,
                               env=env, timeout=timeout_s)
            txt = q.stdout + q.stderr
            return rel, {"key": keys[rel], "theorems": _axioms(txt), "errors": _errors(txt), "ok": q.returncode == 0}

        results = {rel: cache[rel] for rel in targets if rel not in todo}
        done = len(results)
        if done:
            r.progress("axioms", done, len(targets), cached=done)
        workers = max(1, min(len(todo), WORKERS))
        with ThreadPoolExecutor(max_workers=workers) as ex:
            for fut in as_completed([ex.submit(one, rel) for rel in todo]):
                rel, res = fut.result()
                results[rel] = res
                if res["ok"] and not res["errors"]:
                    cache[rel] = res          # only cache clean results
                done += 1
                r.progress("axioms", done, len(targets), theorems=sum(len(v["theorems"]) for v in results.values()))
        _save_cache(cache)
        for rel in targets:
            for name, v in results[rel]["theorems"].items():
                thms[name] = {**v, "file": rel}
            errs += results[rel]["errors"]
        out["cached_files"] = len(targets) - len(todo)
        out["checked_files"] = len(todo)
        out["errors"] += errs
        out["theorems"] = thms
        out["proved"] = sorted(k for k, v in thms.items() if v["status"] == "proved")
        out["open"] = sorted(k for k, v in thms.items() if v["status"] != "proved")
        r.done("axioms", proved=len(out["proved"]), open=len(out["open"]))
        r.finish("ok" if not out["open"] and not errs else "partial",
                 {"proved": len(out["proved"]), "open": len(out["open"])})
        return out


LAST = ROOT / "ledger" / "prove_last.json"
_lock = threading.Lock()


def _bg(files):
    try:
        res = _audit(files)
    except Exception as e:  # noqa: BLE001
        res = {"build_ok": False, "errors": [f"{type(e).__name__}: {e}"]}
    res["finished"] = time.time()
    res["files"] = files
    LAST.write_text(json.dumps(res, indent=1, default=str))
    _lock.release()


def audit(files: list[str] | None = None) -> dict:
    """Start a build+audit in the background (builds can exceed the tool-call timeout).
    The result lands in ledger/prove_last.json."""
    if not _lock.acquire(blocking=False):
        return {"started": False, "reason": "a prove run is already in progress"}
    LAST.write_text(json.dumps({"running": True, "started": time.time(), "files": files}))
    threading.Thread(target=_bg, args=(files,), daemon=True).start()
    return {"started": True, "result_file": str(LAST)}
