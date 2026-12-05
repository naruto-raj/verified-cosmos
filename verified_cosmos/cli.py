"""vcosmos: reproduce and inspect the certificates.

  vcosmos reproduce [--python-only] [--quick] [--workers N] [ID ...]   re-run the published configs
  vcosmos certify DATASET [--mode M] [--k K] [--threshold T] [--corr] [--ref-mass M] [--ms-floor]
  vcosmos prove                                build lean/physics and audit the axioms of every theorem
  vcosmos explain SOURCE_ID [--dataset D]      show the claim, the integers and the Lean theorem
  vcosmos claims [--status S]                  list ledger claims
  vcosmos snapshots                            verify the hash of every data snapshot
"""
from __future__ import annotations

import argparse
import json
import sys


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(prog="vcosmos", description=__doc__,
                                formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("reproduce")
    r.add_argument("ids", nargs="*")
    r.add_argument("--python-only", action="store_true", help="skip Lean; evaluate the inequalities in Python")
    r.add_argument("--quick", action="store_true", help="skip the two slow correlated neutron-star configs")
    r.add_argument("--workers", type=int, help="parallel Lean processes (default: half the cores, max 8)")
    c = sub.add_parser("certify")
    c.add_argument("dataset")
    c.add_argument("--mode", default="dark", choices=["dark", "luminous", "spectro", "twostar"])
    c.add_argument("--k", type=float, default=3.0)
    c.add_argument("--threshold", type=float, default=3.0)
    c.add_argument("--plx-bias", type=float, default=0.05)
    c.add_argument("--corr", action="store_true")
    c.add_argument("--ref-mass", type=float)
    c.add_argument("--ms-floor", action="store_true")
    sub.add_parser("prove")
    e = sub.add_parser("explain")
    e.add_argument("source_id")
    e.add_argument("--dataset")
    q = sub.add_parser("claims")
    q.add_argument("--status")
    q.add_argument("--limit", type=int, default=50)
    sub.add_parser("snapshots")
    a = p.parse_args(argv)

    if a.cmd == "reproduce":
        from . import certify, reproduce
        if a.workers:
            certify.WORKERS = max(1, a.workers)
        return reproduce.run(a.ids or None, lean=not a.python_only, quick=a.quick)
    if a.cmd == "certify":
        from . import pipeline
        out = pipeline.certify_dataset(a.dataset, threshold=a.threshold, k=a.k, plx_bias=a.plx_bias,
                                       mode=a.mode, corr=a.corr, ref_mass=a.ref_mass, ms_floor=a.ms_floor)
        print(json.dumps({k: v for k, v in out.items() if k != "benchmark"}, indent=1, default=str))
        return 1 if out["conflicts"] else 0
    if a.cmd == "prove":
        from . import proofs
        res = proofs._audit()
        print(json.dumps({k: res.get(k) for k in ("build_ok", "build_s", "proved", "open", "errors")},
                         indent=1, default=str))
        return 0 if res.get("build_ok") and not res.get("open") else 1
    if a.cmd == "explain":
        from . import trace
        print(json.dumps(trace.explain(a.source_id, a.dataset), indent=1, default=str))
        return 0
    if a.cmd == "claims":
        from . import ledger
        print(ledger.show(a.status, a.limit).to_string())
        return 0
    if a.cmd == "snapshots":
        from . import reproduce
        return 0 if reproduce.verify_snapshots() else 1
    return 2


if __name__ == "__main__":
    sys.exit(main())
