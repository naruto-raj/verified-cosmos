"""Explain one claim: catalogue values -> worst-case bounds -> integer inequality -> Lean -> verdict."""
from __future__ import annotations

import math
import re
from fractions import Fraction

import duckdb
import pandas as pd

from . import certify, data, ledger

KYR = 365250000


def _params(theorem: str) -> dict:
    m = re.search(r"_T([0-9o]+)_k([0-9p]+)(?:_zp([0-9p]+))?", theorem or "")
    if not m:
        return {}
    return {"T": Fraction(m.group(1).replace("o", "/")), "k": float(m.group(2).replace("p", ".")),
            "zp": float(m.group(3).replace("p", ".")) if m.group(3) else 0.0}


def _theorem_text(lean_file: str | None, lean_theorem: str | None) -> str:
    if not lean_file or not lean_theorem:
        return ""
    path = data.ROOT / lean_file
    if not path.exists():
        return ""
    short = lean_theorem.split(".")[-1]
    lines = path.read_text().splitlines()
    for i, l in enumerate(lines):
        if l.startswith(f"theorem {short} "):
            return "\n".join(lines[i:i + 3])
    return ""


def latest_claim(source_id: int, dataset: str | None = None) -> pd.Series | None:
    con = duckdb.connect(str(ledger.DB), read_only=True)
    q = "SELECT * FROM claims WHERE source_id = ?"
    args: list = [int(source_id)]
    if dataset:
        q += " AND data_name = ?"
        args.append(dataset)
    df = con.execute(q + " ORDER BY created_utc DESC LIMIT 1", args).df()
    con.close()
    return None if df.empty else df.iloc[0]


def resolve_id(source_id: int | str, dataset: str | None = None) -> int | None:
    """Exact ledger source_id for an id given as a string (preferred) or an int. An id that a JSON
    client rounded to float64 is accepted only when exactly one ledger source_id equals it as a
    float; otherwise None."""
    sid = int(str(source_id).strip())
    flt, extra = (" AND data_name = ?", [dataset]) if dataset else ("", [])
    con = duckdb.connect(str(ledger.DB), read_only=True)
    try:
        if con.execute("SELECT 1 FROM claims WHERE source_id = ?" + flt + " LIMIT 1", [sid] + extra).fetchone():
            return sid
        near = con.execute("SELECT DISTINCT source_id FROM claims WHERE CAST(source_id AS DOUBLE) = ?" + flt,
                           [float(sid)] + extra).fetchall()
    finally:
        con.close()
    return int(near[0][0]) if len(near) == 1 else None


def explain(source_id: int | str, dataset: str | None = None) -> dict:
    asked = source_id
    source_id = resolve_id(source_id, dataset)
    claim = None if source_id is None else latest_claim(source_id, dataset)
    if claim is None:
        return {"error": f"no claim for source {asked}" + (f" in {dataset}" if dataset else "")}
    frame, _ = data.load(claim["data_name"])
    row = frame[frame.source_id == int(source_id)]
    out = {"source_id": int(source_id), "dataset": claim["data_name"], "status": claim["status"],
           "statement": claim["statement"], "assumptions": claim["assumptions"],
           "data_sha256": claim["data_sha256"], "lean_file": claim["lean_file"],
           "lean_theorem": claim["lean_theorem"], "python_agrees": claim["python_agrees"],
           "f_point_estimate": claim["f_estimate"],
           "caveats": claim.get("caveats") if "caveats" in claim else None}
    for c in ("gaia_black_hole_name", "refute_reason", "m2_lower", "mass_function_astro_lower"):
        if c in row and not row.empty and pd.notna(row.iloc[0][c]):
            out[c] = row.iloc[0][c]
    prm = _params(claim["lean_theorem"])
    if row.empty or not prm:
        return out
    if re.search(r"MassLum(M1k)?(Corr)?_", claim["lean_theorem"] or ""):
        out["lean"] = _theorem_text(claim["lean_file"], claim["lean_theorem"])
        cat = {c: (None if c not in row or pd.isna(row.iloc[0][c]) else float(row.iloc[0][c]))
               for c in ("m1_lower", "m1_upper", "fluxratio_upper")}
        out["catalogue"] = cat
        widened = "MassLumM1k" in claim["lean_theorem"]
        on_ellipsoid = "Corr_" in claim["lean_theorem"]
        if widened and cat["m1_lower"] is not None and cat["m1_upper"] is not None:
            mid, hw, wlo, whi = certify.m1_widened(cat["m1_lower"], cat["m1_upper"], prm["k"])
            out["primary_mass_range"] = {"rule": "midpoint +/- max(k, 1) x half-width, lower end clipped at 0",
                                         "k": prm["k"], "mid": float(mid), "half_width": float(hw),
                                         "m1_lower_used": float(wlo), "m1_upper_used": float(whi),
                                         "ml": math.floor(wlo * 1000), "mh": math.ceil(whi * 1000)}
        out["note"] = ("luminous-companion certificate (massGtLum): the four numbers after the orbit are T, "
                       "primary-mass lower and upper limit (ml, mh), and flux bound, each x1000; see "
                       "GaiaPhysics.Luminous"
                       + ("; primary-mass range = ESA's 16-84% range widened k-fold about its midpoint"
                          if widened else
                          "; primary-mass range = ESA's 16-84% range as hard limits (not widened with k)")
                       + ("; correlation-aware (massGtLumCorr): the orbit is the joint k-sigma ellipsoid of "
                          "(a0, period, parallax) clamped to the k-sigma box, followed by the grid size and then "
                          "T, ml, mh, flux bound; see GaiaCore.Corr and GaiaPhysics.Corr "
                          "(lum_corr_certificate_sound)" if on_ellipsoid else ""))
        return out
    if re.search(r"TwoStar(R[0-9p]+|F)?_", claim["lean_theorem"] or ""):
        out["lean"] = _theorem_text(claim["lean_file"], claim["lean_theorem"])
        cat = {c: (None if c not in row or pd.isna(row.iloc[0][c]) else float(row.iloc[0][c]))
               for c in ("m1_lower", "m1_upper")}
        out["catalogue"] = cat
        if cat["m1_lower"] is not None and cat["m1_upper"] is not None:
            mid, hw, wlo, whi = certify.m1_widened(cat["m1_lower"], cat["m1_upper"], prm["k"])
            out["primary_mass_range"] = {"rule": "midpoint +/- max(k, 1) x half-width, lower end clipped at 0",
                                         "k": prm["k"], "mid": float(mid), "half_width": float(hw),
                                         "m1_upper_used": float(whi), "mh": math.ceil(whi * 1000)}
        out["note"] = ("two-star exclusion (massFnGtA0 with threshold mh/1000 = primary-mass upper limit): the "
                       "photocentre mass function exceeds the visible star's mass, which no companion of one or "
                       "two stars obeying Assumption A can produce; see GaiaPhysics.Triple (two_star_excluded). "
                       "For a TwoStarR<Mr> module the threshold is max(primary-mass upper limit, 2*Mr) and the "
                       "assumption is R with reference mass Mr (two_star_excluded_ref). "
                       "For a TwoStarF module the threshold is 2/5 of the primary-mass upper limit and the "
                       "assumption is the main-sequence light floor MainSeqLike (two_star_excluded_floor). "
                       "The T in the Lean module name is unused in this mode.")
        return out
    if "MassFnCorr_" in (claim["lean_theorem"] or ""):
        out["lean"] = _theorem_text(claim["lean_file"], claim["lean_theorem"])
        out["note"] = ("correlation-aware certificate (massFnGtCorr): joint k-sigma ellipsoid of "
                       "(a0, period, parallax) with the catalogue correlations, clamped to the k-sigma box; "
                       "see GaiaCore.Corr, GaiaPhysics.Corr and verified_cosmos/corr.py")
        return out
    if "MassFnSpec_" in (claim["lean_theorem"] or ""):
        out["lean"] = _theorem_text(claim["lean_file"], claim["lean_theorem"])
        if not row.empty:
            out["catalogue"] = {c: (None if c not in row or pd.isna(row.iloc[0][c]) else float(row.iloc[0][c]))
                                for c in ("semi_amplitude_primary", "semi_amplitude_primary_error", "period",
                                          "period_error", "eccentricity", "eccentricity_error")}
        out["note"] = ("spectroscopic certificate (massFnSpecGt): K1 (m/s) and period (micro-days) at their "
                       "k-sigma low ends, eccentricity (1e-6) at its k-sigma high end; no parallax; "
                       "see GaiaCore.Certificate and GaiaPhysics.Soundness (spec_certificate_sound)")
        return out
    r = row.iloc[0]
    g = lambda c: None if c not in r or pd.isna(r[c]) else float(r[c])  # noqa: E731
    T, k, zp = prm["T"], prm["k"], prm["zp"]
    plx, eplx, per, eper = g("parallax"), g("parallax_error"), g("period"), g("period_error")
    bias = max(zp, abs(g("tentative_parallax_bias") or 0.0))
    plx_hi = math.ceil((plx + bias + k * eplx) * 1000)
    per_hi = math.ceil((per + k * eper) * 1_000_000)
    if all(g(f"{c}_thiele_innes") is not None for c in "abfg"):
        ivs = [certify._iv(g(f"{c}_thiele_innes"), g(f"{c}_thiele_innes_error"), k) for c in "abfg"]
        two_u = sum(certify._sqmin(lo, hi) for lo, hi in ivs)
        a0_lo_mas = math.sqrt(two_u / 2) / 1000
        lhs = two_u ** 3 * T.denominator ** 2 * KYR ** 4
        rhs = 8 * T.numerator ** 2 * plx_hi ** 6 * per_hi ** 4
        method = "Thiele-Innes (a0^2 >= u)"
    else:
        a0_lo = max(math.floor((g("semi_major_axis") - k * g("semi_major_axis_error")) * 1000), 0)
        a0_lo_mas = a0_lo / 1000
        lhs = a0_lo ** 3 * KYR ** 2 * T.denominator
        rhs = T.numerator * plx_hi ** 3 * per_hi ** 2
        method = "photocentre semi-major axis a0"
    f_lo = (a0_lo_mas / (plx_hi / 1000)) ** 3 / ((per_hi / 1e6) / 365.25) ** 2
    out.update({
        "params": {"T": str(T), "k": k, "plx_bias_allowance_mas": zp, "bias_used_mas": bias},
        "catalogue": {"parallax_mas": plx, "parallax_error": eplx, "period_d": per, "period_error": eper,
                      "a0_mas": g("semi_major_axis"), "a0_error": g("semi_major_axis_error")},
        "worst_case": {"method": method, "a0_lower_mas": round(a0_lo_mas, 6),
                       "parallax_upper_mas": plx_hi / 1000, "period_upper_d": per_hi / 1e6,
                       "f_lower_bound_msun": round(f_lo, 4)},
        "inequality": {"lhs": str(lhs), "rhs": str(rhs), "holds": lhs > rhs},
        "lean": _theorem_text(claim["lean_file"], claim["lean_theorem"]),
    })
    return out
