"""Turn orbit rows into Lean certificates and let the Lean kernel check them.

Fail-closed: a star is `certified` only when Lean positively reports that its
theorem was accepted and depends on no axioms. No evidence means `unverified`.
"""
from __future__ import annotations

import hashlib
import math
import os
import pathlib
import re
import subprocess
from dataclasses import dataclass
from fractions import Fraction

import pandas as pd

from . import corr as corr_mod
from .data import ROOT

LEAN_CORE = ROOT / "lean" / "core"
CERTS = LEAN_CORE / "Certs"
CHECKER = "Lean 4 kernel, `decide`, GaiaCore.massFnGt; accepted only if `#print axioms` reports none"
CHUNK = 250          # theorems per Lean file
TIMEOUT_S = 900      # per file
SPEC_C = 9651125 * 10 ** 15   # GaiaCore.specC: upper bound on 2*pi*G*Msun in (m/s)^3 * micro-day per Msun


@dataclass
class Cert:
    source_id: int
    theorem: str             # short name, e.g. s123
    lean_expr: str
    python_ok: bool          # Python's own evaluation of the same inequality
    f_estimate: float        # point estimate of the mass function, for context only
    skip_reason: str | None = None
    full_name: str = ""      # Certs.<tag>.<theorem>
    lean_file: str = ""      # path relative to lean/core
    expect: bool = True      # the Bool the checker must return (False: proves the check FAILS)
    tactic: str = "decide"   # proof of the theorem; the corr certificate needs `decide +kernel`
    flux_zero: bool = False  # luminous mode: flux bound is 0, so the companion is in effect assumed dark
    m1_free: bool | None = None  # luminous mode: check also passes with no lower limit on the primary mass
    m1_hi: float | None = None   # twostar mode: the primary-mass upper limit used as the threshold, Msun


def _iv(v: float, e: float, k: float) -> tuple[int, int]:
    """k-sigma interval in µas, rounded outwards so it can only get wider."""
    return math.floor((v - k * e) * 1000), math.ceil((v + k * e) * 1000)


def _sqmin(lo: int, hi: int) -> int:
    return 0 if lo <= 0 <= hi else min(lo * lo, hi * hi)


def f_point(r) -> float:
    A, B, F, G = r.a_thiele_innes, r.b_thiele_innes, r.f_thiele_innes, r.g_thiele_innes
    u = (A * A + B * B + F * F + G * G) / 2
    v = A * G - B * F
    a0 = math.sqrt(u + math.sqrt(max(u * u - v * v, 0.0)))
    return (a0 / _plx_point(r, r.parallax)) ** 3 / (r.period / 365.25) ** 2


def _num(r, col):
    v = getattr(r, col, None)
    return None if v is None or pd.isna(v) else float(v)


def _plx_point(r, plx: float) -> float:
    """Parallax for the point estimate f_estimate (context only, never part of a certificate):
    the catalogue value corrected by the signed tentative_parallax_bias when the snapshot carries
    that column (Gaia convention: corrected = parallax - bias)."""
    return plx - (_num(r, "tentative_parallax_bias") or 0.0)


def _spectro(r, sid: int, name: str, tn: int, td: int, k: float) -> Cert:
    """Spectroscopic certificate (`GaiaCore.massFnSpecGt`) for one row: the primary's velocity
    semi-amplitude K1 and the period at their k-sigma low ends, the eccentricity at its k-sigma high
    end. Uses no parallax and no astrometry. f_estimate is the spectroscopic mass function."""
    nan = float("nan")
    K, eK = _num(r, "semi_amplitude_primary"), _num(r, "semi_amplitude_primary_error")
    per, eper = _num(r, "period"), _num(r, "period_error")
    ecc, eecc = _num(r, "eccentricity"), _num(r, "eccentricity_error")
    if None in (K, eK):
        return Cert(sid, name, "", False, nan, "no radial-velocity semi-amplitude (semi_amplitude_primary)")
    if None in (per, eper, ecc, eecc):
        return Cert(sid, name, "", False, nan, "missing period or eccentricity values")
    if min(eK, eper, eecc) < 0 or ecc < 0:
        return Cert(sid, name, "", False, nan, "invalid catalogue value (negative error or eccentricity)")
    f_est = K ** 3 * per * max(1 - ecc * ecc, 0.0) ** 1.5 * 1.0361e-7
    k_lo = math.floor((K - k * eK) * 1000)               # km/s -> m/s, rounded down
    p_lo = math.floor((per - k * eper) * 1_000_000)      # d -> micro-days, rounded down
    e_hi = math.ceil((ecc + k * eecc) * 1_000_000)       # units of 1e-6, rounded up
    if k_lo <= 0 or p_lo <= 0:
        return Cert(sid, name, "", False, f_est, "semi-amplitude or period not significant at k-sigma")
    if e_hi >= 1_000_000:
        return Cert(sid, name, "", False, f_est, "eccentricity upper bound reaches 1 at k-sigma")
    py_ok = (td > 0 and
             tn ** 2 * SPEC_C ** 2 * 10 ** 36 < k_lo ** 6 * p_lo ** 2 * (10 ** 12 - e_hi ** 2) ** 3 * td ** 2)
    expr = f"massFnSpecGt {{ kLo := {k_lo}, periodLo := {p_lo}, eccHi := {e_hi} }} {tn} {td}"
    return Cert(sid, name, expr, py_ok, f_est)


def m1_widened(m1lo: float, m1hi: float, k: float) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """ESA's 16-84% primary-mass range widened max(k, 1)-fold about its midpoint, lower end clipped
    at 0: (mid, half-width, lower, upper) in Msun. Exact rational arithmetic on the stored values, so
    the floor/ceil taken afterwards rounds strictly outwards."""
    lo, hi = Fraction(m1lo), Fraction(m1hi)
    mid, hw = (lo + hi) / 2, (hi - lo) / 2
    kk = max(Fraction(str(float(k))), Fraction(1))
    return mid, hw, max(mid - kk * hw, Fraction(0)), mid + kk * hw


def build(df: pd.DataFrame, threshold: Fraction, k: float, plx_bias: float = 0.05,
          mode: str = "dark", corr: bool = False, m1_scale: bool = False,
          ref_mass: float | None = None, ms_floor: bool = False) -> list[Cert]:
    """One certificate per row. Uses Thiele-Innes elements when present,
    otherwise the photocentre semi-major axis a0 (DR4 `Orbital` solutions).

    plx_bias (mas): allowance for the parallax zero-point. The true parallax may be
    larger than catalogued, which lowers f, so the upper bound is widened by
    max(plx_bias, |tentative_parallax_bias|) when that column exists.

    mode="luminous" drops the dark-companion assumption: it needs a0 plus the primary's
    mass range (m1_lower, m1_upper) and an upper bound on the companion's light share
    (fluxratio_upper, used as beta_max; conservative because F2/F1 >= F2/(F1+F2)).
    Stars ESA refutes (refute_reason set, e.g. eclipsing) are skipped in luminous mode: their
    catalogue flux/mass bounds can contradict the data (eclipsing yet fluxratio_upper = 0).

    m1_scale=True (luminous mode): m1_lower..m1_upper is ESA's 16-84% interval of an
    isochrone-model mass, not a k-sigma bound. Widen it max(k, 1)-fold about its midpoint
    (lower end clipped at 0, see m1_widened) before rounding outwards, so the claim's k also
    applies to the primary mass. False keeps the catalogue range as hard limits at every k.
    pipeline.certify_dataset widens by default; max_bound and scan still use hard limits.
    The Lean checker and its soundness theorem are the same either way: only the integers
    passed as the primary-mass range change.

    mode="twostar" asks a different question: can the companion be one or two main-sequence stars
    (a single star, or the inner pair of a hierarchical triple)? It runs the dark box checker
    `GaiaCore.massFnGtA0` with the star's own primary-mass upper limit (m1 range widened k-fold, see
    m1_widened) as the threshold; `threshold` is ignored. Sound by GaiaPhysics.two_star_excluded under
    Assumption A (a companion star at least as massive as the visible star is at least as bright per
    unit mass), which can fail for evolved visible stars. Needs a0 and m1_lower, m1_upper.
    With ref_mass = Mr (Msun) the threshold is max(primary-mass upper limit, 2*Mr) and the claim rests
    on Assumption R instead (every companion star heavier than Mr is at least as bright per unit mass
    as the visible star's light divided by Mr); sound by GaiaPhysics.two_star_excluded_ref. Use it for
    evolved visible stars, with Mr justified per star (mass cap or light: see GaiaPhysics/Triple.lean).
    With ms_floor=True the threshold is 2/5 of the primary-mass upper limit and the claim rests on the
    main-sequence light floor `MainSeqLike` (GaiaPhysics/TripleFloor.lean); sound by
    GaiaPhysics.two_star_excluded_floor. For visible stars on the main sequence only.

    corr=True (dark mode, a0 solutions only): bound the joint k-sigma error ellipsoid of
    (a0, period, parallax) built from the catalogue correlations instead of the k-sigma box
    (`GaiaCore.massFnGtCorr`, see verified_cosmos/corr.py). Needs the `correlations` column.
    With mode="luminous" the same ellipsoid replaces the box in both luminous inequalities
    (`GaiaCore.massGtLumCorr`, sound by GaiaPhysics.lum_corr_certificate_sound); the primary-mass
    range and the flux bound are used exactly as without corr.

    mode="spectro" uses the radial-velocity orbit of the primary instead of the astrometry: the
    spectroscopic mass function K1^3 P (1-e^2)^(3/2) / (2 pi G) <= M2 (`GaiaCore.massFnSpecGt`).
    It needs semi_amplitude_primary and eccentricity (AstroSpectroSB1 rows) and uses neither the
    parallax nor the dark-companion assumption; plx_bias is ignored."""
    if corr and mode not in ("dark", "luminous"):
        raise ValueError("corr=True is only implemented for mode='dark' and mode='luminous'")
    tn, td = threshold.numerator, threshold.denominator
    T = threshold
    out = []
    for r in df.itertuples(index=False):
        sid = int(r.source_id)
        name = f"s{sid}"
        if mode == "spectro":
            out.append(_spectro(r, sid, name, tn, td, k))
            continue
        plx, eplx = _num(r, "parallax"), _num(r, "parallax_error")
        per, eper = _num(r, "period"), _num(r, "period_error")
        if None in (plx, eplx, per, eper):
            out.append(Cert(sid, name, "", False, float("nan"), "missing parallax or period values"))
            continue
        if plx - k * eplx <= 0:
            out.append(Cert(sid, name, "", False, float("nan"), "parallax not significant at k-sigma"))
            continue
        bias = max(plx_bias, abs(_num(r, "tentative_parallax_bias") or 0.0))
        plx_hi = math.ceil((plx + bias + k * eplx) * 1000)
        per_hi = math.ceil((per + k * eper) * 1_000_000)
        if mode == "luminous":
            a0, ea0 = _num(r, "semi_major_axis"), _num(r, "semi_major_axis_error")
            m1lo, m1hi, fr = _num(r, "m1_lower"), _num(r, "m1_upper"), _num(r, "fluxratio_upper")
            if None in (a0, ea0):
                out.append(Cert(sid, name, "", False, float("nan"), "luminous mode needs a0 (semi_major_axis)"))
                continue
            if None in (m1lo, m1hi, fr):
                out.append(Cert(sid, name, "", False, float("nan"), "no primary-mass range or flux-ratio bound"))
                continue
            if fr < 0 or m1lo < 0 or m1hi < m1lo:
                out.append(Cert(sid, name, "", False, float("nan"),
                                f"invalid catalogue bound (fluxratio_upper={fr:.4g}, m1={m1lo:.4g}..{m1hi:.4g})"))
                continue
            rr = getattr(r, "refute_reason", None)
            if rr is not None and not pd.isna(rr) and str(rr).strip() not in ("", "nan", "None"):
                out.append(Cert(sid, name, "", False, float("nan"),
                                f"ESA refuted ({str(rr).strip()}); luminous mode relies on ESA's flux and "
                                "primary-mass bounds, so it is not applied"))
                continue
            if fr >= 1:
                out.append(Cert(sid, name, "", False, float("nan"), "flux bound >= 1 constrains nothing"))
                continue
            t = T * 1000
            if t.denominator != 1:
                raise ValueError("luminous mode needs a threshold with at most 3 decimals")
            t = int(t)
            ml, mh, b = math.floor(m1lo * 1000), math.ceil(m1hi * 1000), math.ceil(fr * 1000)
            if m1_scale:
                _, _, wlo, whi = m1_widened(m1lo, m1hi, k)
                ml, mh = math.floor(wlo * 1000), math.ceil(whi * 1000)
            if corr:
                f_est = (a0 / _plx_point(r, plx)) ** 3 / (per / 365.25) ** 2
                g = corr_mod.for_row(r, a0, ea0, per, eper, plx, eplx, k, bias)
                if isinstance(g, str):      # no usable correlations for this row: say why, certify nothing
                    out.append(Cert(sid, name, "", False, f_est, g))
                    continue
                py_ok = corr_mod.ok_lum(g, t, ml, mh, b)
                # Context for the claim text only: would the same check pass with m1 lower limit 0?
                m1_free = corr_mod.ok(g, t ** 3, 1000 * t ** 2) if py_ok else None
                out.append(Cert(sid, name, corr_mod.lean_expr_lum(g, t, ml, mh, b), py_ok, f_est,
                                tactic=corr_mod.TACTIC, flux_zero=(b == 0), m1_free=m1_free))
                continue
            a0_lo = max(math.floor((a0 - k * ea0) * 1000), 0)
            K = 365250000
            py_ok = (t > 0 and ml <= mh and
                     a0_lo ** 3 * K ** 2 * 1000 * (ml + t) ** 2 > t ** 3 * plx_hi ** 3 * per_hi ** 2 and
                     a0_lo ** 3 * K ** 2 * 1000 ** 4 > (mh + t) * b ** 3 * plx_hi ** 3 * per_hi ** 2)
            expr = (f"massGtLum {{ a0Lo := {a0_lo}, plxHi := {plx_hi}, periodHi := {per_hi} }} "
                    f"{t} {ml} {mh} {b}")
            # Context for the claim text only: would the same check pass with m1 lower limit 0?
            m1_free = (a0_lo ** 3 * K ** 2 * 1000 * t ** 2 > t ** 3 * plx_hi ** 3 * per_hi ** 2) if py_ok else None
            out.append(Cert(sid, name, expr, py_ok, (a0 / _plx_point(r, plx)) ** 3 / (per / 365.25) ** 2,
                            flux_zero=(b == 0), m1_free=m1_free))
            continue
        if mode == "twostar":
            a0, ea0 = _num(r, "semi_major_axis"), _num(r, "semi_major_axis_error")
            m1lo, m1hi = _num(r, "m1_lower"), _num(r, "m1_upper")
            if None in (a0, ea0):
                out.append(Cert(sid, name, "", False, float("nan"), "two-star mode needs a0 (semi_major_axis)"))
                continue
            if None in (m1lo, m1hi) or m1lo < 0 or m1hi < m1lo or m1hi <= 0:
                out.append(Cert(sid, name, "", False, float("nan"), "no usable primary-mass range (m1_lower, m1_upper)"))
                continue
            _, _, _, whi = m1_widened(m1lo, m1hi, k)
            mh = math.ceil(whi * 1000)                       # threshold = primary-mass upper limit, in 1/1000 Msun
            if ref_mass is not None:                         # Assumption R: also at least twice the reference mass
                mh = max(mh, math.ceil(Fraction(str(float(ref_mass))) * 2000))
            if ms_floor:                                     # Theorem 8: 2/5 of the primary-mass upper limit
                mh = math.ceil(whi * 400)
            a0_lo = max(math.floor((a0 - k * ea0) * 1000), 0)
            py_ok = a0_lo ** 3 * 365250000 ** 2 * 1000 > mh * plx_hi ** 3 * per_hi ** 2
            expr = f"massFnGtA0 {{ a0Lo := {a0_lo}, plxHi := {plx_hi}, periodHi := {per_hi} }} {mh} 1000"
            out.append(Cert(sid, name, expr, py_ok, (a0 / _plx_point(r, plx)) ** 3 / (per / 365.25) ** 2,
                            m1_hi=mh / 1000))
            continue
        if corr:
            a0, ea0 = _num(r, "semi_major_axis"), _num(r, "semi_major_axis_error")
            if None in (a0, ea0):
                out.append(Cert(sid, name, "", False, float("nan"),
                                "correlation-aware mode needs a0 (semi_major_axis)"))
                continue
            f_est = (a0 / _plx_point(r, plx)) ** 3 / (per / 365.25) ** 2
            g = corr_mod.for_row(r, a0, ea0, per, eper, plx, eplx, k, bias)
            if isinstance(g, str):      # no usable correlations for this row: say why, certify nothing
                out.append(Cert(sid, name, "", False, f_est, g))
                continue
            out.append(Cert(sid, name, corr_mod.lean_expr(g, tn, td), corr_mod.ok(g, tn, td), f_est,
                            tactic=corr_mod.TACTIC))
            continue
        ti = [(_num(r, f"{c}_thiele_innes"), _num(r, f"{c}_thiele_innes_error")) for c in "abfg"]
        a0, ea0 = _num(r, "semi_major_axis"), _num(r, "semi_major_axis_error")
        if all(v is not None and e is not None for v, e in ti):
            ivs = [_iv(v, e, k) for v, e in ti]
            two_u = sum(_sqmin(lo, hi) for lo, hi in ivs)
            py_ok = two_u ** 3 * td ** 2 * 365250000 ** 4 > 8 * tn ** 2 * plx_hi ** 6 * per_hi ** 4
            iv = ", ".join(f"{c} := Iv.mk ({lo}) ({hi})" for c, (lo, hi) in zip("ABFG", ivs))
            expr = f"massFnGt {{ {iv}, plxHi := {plx_hi}, periodHi := {per_hi} }} {tn} {td}"
            out.append(Cert(sid, name, expr, py_ok, f_point(r)))
        elif a0 is not None and ea0 is not None:
            a0_lo = max(math.floor((a0 - k * ea0) * 1000), 0)
            py_ok = a0_lo ** 3 * 365250000 ** 2 * td > tn * plx_hi ** 3 * per_hi ** 2
            expr = f"massFnGtA0 {{ a0Lo := {a0_lo}, plxHi := {plx_hi}, periodHi := {per_hi} }} {tn} {td}"
            f_est = (a0 / _plx_point(r, plx)) ** 3 / (per / 365.25) ** 2
            out.append(Cert(sid, name, expr, py_ok, f_est))
        else:
            out.append(Cert(sid, name, "", False, float("nan"), "no orbit size (Thiele-Innes or a0)"))
    return out


def write_lean(certs: list[Cert], tag: str, chunk: int = CHUNK) -> list[str]:
    """Write certificates in chunks; each theorem is followed by `#print axioms`."""
    CERTS.mkdir(exist_ok=True)
    todo = [c for c in certs if not c.skip_reason]
    files = []
    for i in range(0, max(len(todo), 1), chunk):
        part = todo[i:i + chunk]
        if not part:
            break
        ns = f"Certs.{tag}"
        rel = f"Certs/{tag}_{i // chunk:04d}.lean"
        lines = ["import GaiaCore", "open GaiaCore", "", f"namespace {ns}", ""]
        for c in part:
            c.full_name, c.lean_file = f"{ns}.{c.theorem}", rel
            lines += [f"theorem {c.theorem} :", f"    {c.lean_expr} = {'true' if c.expect else 'false'} := by", f"  {c.tactic}",
                      f"#print axioms {c.theorem}", ""]
        lines += [f"end {ns}", ""]
        (LEAN_CORE / rel).write_text("\n".join(lines))
        files.append(rel)
    return files


_NO_AX = re.compile(r"'([\w.]+)' does not depend on any axioms")
_AX = re.compile(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]")


def lean_env() -> dict:
    """Environment with elan's bin on PATH (some launchers start with a minimal PATH)."""
    env = dict(os.environ)
    elan = str(pathlib.Path.home() / ".elan" / "bin")
    env["PATH"] = elan + os.pathsep + env.get("PATH", "")
    return env


# Lean processes run in parallel, one per generated file. Each corr-file needs ~1-2 GB of memory,
# so the default is half the cores (at least 1, at most 8); set VC_LEAN_WORKERS to override.
WORKERS = int(os.environ.get("VC_LEAN_WORKERS", max(1, min(8, (os.cpu_count() or 2) // 2))))


def _check_file(rel: str, env: dict, timeout_s: int) -> dict[str, str]:
    """Elaborate one certificate file; return {theorem: verdict} from its `#print axioms` lines."""
    try:
        p = subprocess.run(["lake", "env", "lean", "-DmaxErrors=1000000", rel], cwd=LEAN_CORE,
                           capture_output=True, text=True, timeout=timeout_s, env=env)
        log = p.stdout + p.stderr
    except subprocess.TimeoutExpired as e:
        log = (e.stdout or b"").decode() if isinstance(e.stdout, bytes) else (e.stdout or "")
        print(f"WARNING {rel}: Lean timed out after {timeout_s}s; unreported theorems stay unverified")
    ev: dict[str, str] = {}
    for m in _NO_AX.finditer(log):
        ev[m.group(1)] = "certified"
    for m in _AX.finditer(log):
        axioms = {a.strip() for a in m.group(2).split(",")}
        ev[m.group(1)] = "rejected" if "sorryAx" in axioms else "rejected_axioms"
    return ev


def run_lean(files: list[str], certs: list[Cert], timeout_s: int = TIMEOUT_S,
             progress=None, workers: int | None = None) -> dict[str, str]:
    """Return status per full theorem name: certified | rejected | unverified.
    Files are checked in parallel (`workers`, default WORKERS); each file is independent and
    only reads the prebuilt GaiaCore. `progress(i, n, counts)` is called after each file."""
    from concurrent.futures import ThreadPoolExecutor, as_completed

    env = lean_env()
    subprocess.run(["lake", "build", "GaiaCore"], cwd=LEAN_CORE, check=True, capture_output=True, env=env)
    evidence: dict[str, str] = {}
    n = max(1, min(workers or WORKERS, len(files) or 1))
    with ThreadPoolExecutor(max_workers=n) as ex:
        futs = [ex.submit(_check_file, rel, env, timeout_s) for rel in files]
        for i, fut in enumerate(as_completed(futs)):
            evidence.update(fut.result())
            if progress:
                vals = list(evidence.values())
                progress(i + 1, len(files), {"certified": vals.count("certified"),
                                             "rejected": vals.count("rejected")})
    out = {}
    for c in certs:
        if c.skip_reason:
            continue
        out[c.full_name] = {"certified": "certified", "rejected": "rejected"}.get(
            evidence.get(c.full_name, ""), "unverified")
    return out


def file_sha(path) -> str:
    return hashlib.sha256(open(path, "rb").read()).hexdigest()
