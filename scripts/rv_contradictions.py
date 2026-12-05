"""Count DR4 astrometric orbits whose predicted radial-velocity swing Gaia's own RVs rule out.

Plain floating point, NOT Lean-certified. Queries the live ESA Gaia archive (anonymous async TAP:
60 s per job, 50,000 rows per result, so the sky is split into source_id ranges and any range that
hits the row cap is split again).

Sample: nss_two_body_orbit solution_type 'Orbital' joined with all_source_rvs, with inclination,
eccentricity, a0, parallax and period present, rv_std_dev present, >= 10 RV transits, and a predicted
semi-amplitude K_pred > 10 km/s (needed by every contradiction below).

K = 10879.0 km/s * (a0/parallax) [AU] * sin i / (P [d] * sqrt(1 - e^2))   (10879 = 2 pi AU / 1 day)
K_lo: a0 - 3s, parallax + 3s, P + 3s, e - 3s (floored at 0), sin i at the end of i +- 3s farthest
from 90 deg (0 if that end passes 0 or 180).
Gross contradiction: K_lo > 20 km/s, rv_amplitude_robust < 0.2 * 2 K_lo, rv_chisq_pvalue > 0.01.

Usage: python scripts/rv_contradictions.py [--out contradictions.csv]
"""
from __future__ import annotations

import argparse
import csv
import io
import math
import sys
import time
import urllib.parse
import urllib.request

TAP = "https://gea.esac.esa.int/tap-server/tap/async"
MAX_ID = 6917528997577384320
CAP = 50000
COLS = ("n.source_id, n.period, n.period_error, n.eccentricity, n.eccentricity_error, n.inclination, "
        "n.inclination_error, n.semi_major_axis, n.semi_major_axis_error, n.parallax, n.parallax_error, "
        "n.significance, r.grvs_mag, r.rv_nb_transits, r.rv_std_dev, r.rv_chisq_pvalue, "
        "r.rv_amplitude_robust, r.rv_mean_of_errors")
WHERE = ("n.solution_type = 'Orbital' AND n.inclination IS NOT NULL AND n.eccentricity < 1 "
         "AND n.semi_major_axis > 0 AND n.parallax > 0 AND n.period > 0 AND r.rv_std_dev IS NOT NULL "
         "AND r.rv_nb_transits >= 10 AND 10879.0 * n.semi_major_axis / n.parallax * "
         "SIN(RADIANS(n.inclination)) / n.period > 10.0 * SQRT(1.0 - n.eccentricity * n.eccentricity)")


def _query(lo: int, hi: int) -> list[dict]:
    q = (f"SELECT {COLS} FROM gaiadr4.nss_two_body_orbit AS n JOIN gaiadr4.all_source_rvs AS r "
         f"ON r.source_id = n.source_id WHERE {WHERE} AND n.source_id >= {lo} AND n.source_id < {hi}")
    body = urllib.parse.urlencode({"REQUEST": "doQuery", "LANG": "ADQL", "FORMAT": "csv",
                                   "PHASE": "RUN", "QUERY": q}).encode()
    job = urllib.request.urlopen(urllib.request.Request(TAP, data=body)).geturl()
    for _ in range(120):
        phase = urllib.request.urlopen(job + "/phase").read().decode().strip()
        if phase == "COMPLETED":
            break
        if phase in ("ERROR", "ABORTED"):
            raise RuntimeError(f"TAP job {job} {phase}")
        time.sleep(2)
    text = urllib.request.urlopen(job + "/results/result").read().decode()
    return list(csv.DictReader(io.StringIO(text)))


def fetch(n_chunks: int = 24) -> list[dict]:
    rows, todo = [], [(MAX_ID * i // n_chunks, MAX_ID * (i + 1) // n_chunks) for i in range(n_chunks)]
    while todo:
        lo, hi = todo.pop(0)
        part = _query(lo, hi)
        if len(part) >= CAP:                      # row cap hit: split the range
            step = (hi - lo) // 6
            todo += [(lo + j * step, hi if j == 5 else lo + (j + 1) * step) for j in range(6)]
            print(f"  range {lo}..{hi} capped, split", file=sys.stderr)
            continue
        rows += part
        print(f"  {len(rows):>7} rows", file=sys.stderr)
    return rows


def _f(r, k):
    v = r.get(k, "")
    return float(v) if v not in ("", None) else math.nan


def k_values(r) -> tuple[float, float]:
    C, R = 10879.0, math.pi / 180
    a0, plx, P, e, inc = (_f(r, x) for x in ("semi_major_axis", "parallax", "period", "eccentricity", "inclination"))
    kpt = C * (a0 / plx) * math.sin(inc * R) / (P * math.sqrt(1 - e * e))
    a0lo = a0 - 3 * (_f(r, "semi_major_axis_error") or 0)
    plxhi = plx + 3 * (_f(r, "parallax_error") or 0)
    phi = P + 3 * (_f(r, "period_error") or 0)
    elo = max(e - 3 * (_f(r, "eccentricity_error") or 0), 0.0)
    d = abs(inc - 90) + 3 * (_f(r, "inclination_error") or 0)
    smin = 0.0 if d >= 90 else math.cos(d * R)
    klo = C * (a0lo / plxhi) * smin / (phi * math.sqrt(1 - elo * elo)) if a0lo > 0 else 0.0
    return kpt, klo


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default="contradictions.csv")
    a = ap.parse_args()
    rows = fetch()
    gross, counts = [], {}
    for r in rows:
        kpt, klo = k_values(r)
        amp, p = _f(r, "rv_amplitude_robust"), _f(r, "rv_chisq_pvalue")
        if math.isnan(amp):
            continue
        for km, f in ((20, 0.2), (10, 0.2), (20, 0.5), (10, 0.5)):
            if klo > km and amp < f * 2 * klo and p > 0.01:
                counts[(km, f)] = counts.get((km, f), 0) + 1
        if klo > 20 and amp < 0.4 * klo and p > 0.01:
            gross.append({"source_id": r["source_id"], "period_d": r["period"], "K_pred": round(kpt, 1),
                          "K_lo": round(klo, 1), "rv_amplitude_robust": r["rv_amplitude_robust"],
                          "rv_std_dev": r["rv_std_dev"], "rv_chisq_pvalue": r["rv_chisq_pvalue"],
                          "grvs_mag": r["grvs_mag"], "inclination": r["inclination"],
                          "significance": r["significance"]})
    print(f"sample (K_pred > 10 km/s): {len(rows)}")
    for (km, f), n in sorted(counts.items()):
        print(f"  K_lo > {km} km/s, amplitude < {f} x 2 K_lo, p > 0.01: {n}")
    with open(a.out, "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=list(gross[0]) if gross else ["source_id"])
        w.writeheader()
        w.writerows(gross)
    print(f"gross contradictions: {len(gross)} -> {a.out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
