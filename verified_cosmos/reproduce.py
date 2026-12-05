"""Re-run every certificate behind the published numbers and compare with results/expected/.

Each config in results/configs.json is certified from the frozen snapshot in data/ (hash checked),
Lean decides every theorem, and the certified set must equal the expected one exactly.
Then the headline numbers are recomputed from the fresh results.
"""
from __future__ import annotations

import csv
import json
import sys
import time

from fractions import Fraction

from . import certify, data, pipeline

RESULTS = data.ROOT / "results"


def _expected(cid: str) -> dict[int, str]:
    with open(RESULTS / "expected" / f"{cid}.csv") as f:
        return {int(r["source_id"]): r["status"] for r in csv.DictReader(f)}


def verify_snapshots() -> bool:
    ok = True
    for man in sorted(data.DATA.glob("*.json")):
        m = json.loads(man.read_text())
        good = data.sha256(data.DATA / m["file"]) == m["sha256"]
        ok &= good
        print(f"  {'ok  ' if good else 'FAIL'} {m['file']:<22} sha256 {m['sha256'][:12]}  rows {m['rows']}")
    return ok


def _python_only(c: dict) -> tuple[set[int], int]:
    """Same integer inequalities, evaluated in Python only (no Lean). Fast sanity check."""
    df, _ = data.load(c["dataset"])
    k = float(c.get("k", 3.0))
    T = Fraction(c.get("threshold", 3.0)).limit_denominator(1000)
    mode = c.get("mode", "dark")
    certs = certify.build(df, T, k, float(c.get("plx_bias", 0.05)), mode, corr=bool(c.get("corr", False)),
                          m1_scale=(mode == "luminous"), ref_mass=c.get("ref_mass"),
                          ms_floor=bool(c.get("ms_floor", False)))
    return {x.source_id for x in certs if not x.skip_reason and x.python_ok}, 0


SLOW = {"ns_lumcorr_k3", "ns_lumcorr_k3p44"}   # 686 correlated luminous certificates each


def run(only: list[str] | None = None, lean: bool = True, quick: bool = False) -> int:
    configs = json.loads((RESULTS / "configs.json").read_text())
    if only:
        configs = [c for c in configs if c["id"] in only]
    if quick:
        configs = [c for c in configs if c["id"] not in SLOW]
    print("Snapshots:")
    if not verify_snapshots():
        print("Snapshot hash mismatch: stop.")
        return 2
    certified: dict[str, set[int]] = {}
    failures = 0
    for c in configs:
        t0 = time.time()
        if lean:
            kw = {k: v for k, v in c.items() if k not in ("id", "dataset")}
            out = pipeline.certify_dataset(c["dataset"], **kw)
            got, conflicts = set(out["certified"]), out["conflicts"]
        else:
            got, n = _python_only(c)
            conflicts = []
        exp = {s for s, v in _expected(c["id"]).items() if v == "certified"}
        certified[c["id"]] = got
        same = got == exp and not conflicts
        failures += not same
        print(f"{'PASS' if same else 'FAIL'} {c['id']:<20} certified {len(got):>4} (expected {len(exp):>4})"
              f"  conflicts {len(conflicts)}  {time.time() - t0:5.0f}s")
        if not same:
            print(f"     only new: {sorted(got - exp)[:10]}  only expected: {sorted(exp - got)[:10]}")
    if not only and not quick:
        headline(certified)
    elif quick:
        print(f"\n--quick: skipped {', '.join(sorted(SLOW))}; headline numbers need the full run")
    print("\nALL PASS" if not failures else f"\n{failures} config(s) differ")
    return 1 if failures else 0


def headline(cert: dict[str, set[int]]) -> None:
    df, _ = data.load("bh_conf1")
    names = {int(s): n for s, n in zip(df.source_id, df.gaia_black_hole_name)}
    named = set(names)

    def n(cid):
        return len(cert[cid] & named)

    any3 = named & (cert["bh_dark_k3"] | cert["bh_dark_corr_k3"] | cert["bh_lum_k3"] | cert["bh_spec_k3"])
    print("\nHeadline numbers (26 named Gaia black holes):")
    print(f"  certified > 3 Msun at 3 sigma by at least one method: {len(any3)}  "
          f"(not: {', '.join(sorted(names[s] for s in named - any3))})")
    print(f"  'not one or two ordinary stars', basic assumption, k=3/4/5: "
          f"{n('bh_twostar_k3')} / {n('bh_twostar_k4')} / {n('bh_twostar_k5')}")
    print(f"  same, stricter version (reference mass 1.5 Msun), k=3/4/5: "
          f"{n('bh_twostar_ref_k3')} / {n('bh_twostar_ref_k4')} / {n('bh_twostar_ref_k5')}")
    print("\nNeutron-star search (729 dark-companion orbits, companion > 1.44 Msun):")
    print(f"  'not ordinary stars' (light floor, k=3): {len(cert['ns_floor_k3'])}")
    print(f"  luminous, correlated, k=3 / k=3.44: {len(cert['ns_lumcorr_k3'])} / {len(cert['ns_lumcorr_k3p44'])}")
    both = cert["ns_floor_k3"] & cert["ns_lumcorr_k3p44"]
    ns, _ = data.load("ns_pool3")
    in_esa = set(ns.loc[ns.confidence_level.notna(), "source_id"].astype(int))
    outside = sorted(both - in_esa)
    print(f"  both tests at k=3.44: {len(both)}; outside ESA's black-hole table: {outside}")
    j = 809741149368202752
    print(f"  {j} > 1.44 Msun: box k=3 {j in cert['ns_lum_box_k3']}, "
          f"corr k=3 {j in cert['ns_lumcorr_k3']}, corr k=3.44 {j in cert['ns_lumcorr_k3p44']}")


def main(argv: list[str] | None = None) -> int:
    argv = list(sys.argv[1:] if argv is None else argv)
    lean = "--python-only" not in argv
    ids = [a for a in argv if not a.startswith("--")]
    return run(ids or None, lean=lean, quick="--quick" in argv)


if __name__ == "__main__":
    raise SystemExit(main())
