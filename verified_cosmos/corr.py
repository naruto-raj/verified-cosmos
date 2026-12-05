"""Correlation-aware certificate inputs: the joint k-sigma ellipsoid of (a0, period, parallax).

The box certificate (`GaiaCore.massFnGtA0`) takes a0 at its k-sigma low end and parallax and period
at their k-sigma high ends at the same time. With the catalogue correlations the three cannot all
sit at those ends together: the joint k-sigma region is the ellipsoid
    (x - mu)^T Sigma^-1 (x - mu) <= k^2,   Sigma_ij = rho_ij * sigma_i * sigma_j,
which lies inside the box. This module turns one catalogue row into the integer certificate checked
by `GaiaCore.massFnGtCorr` (soundness over the reals: `GaiaPhysics.corr_certificate_sound`).

Parametrisation handed to Lean (all integers; a0 and parallax in micro-arcsec, period in micro-days):
    D * a0       >= a0C  + l11*z1
    D * period   <= perC + l21*z1 + l22*z2
    D * parallax <= plxC + l31*z1 + l32*z2 + l33*z3          with  z1^2 + z2^2 + z3^2 <= R^2
i.e. x = mu + L z / D with a lower-triangular integer factor L. Lean splits the (z1, z2) square into
CELLS x CELLS cells, bounds |z3| inside each cell, and checks the mass-function inequality at the
worst corner of every cell that meets the ball (also clamped to the k-sigma box).

Trusted here, not checked by Lean (listed in the claim's assumptions):
  * the catalogue correlation coefficients and the layout of the correlation vector (CORR_ORDER);
  * `factor`: the integer L. It is accepted only if R^2 L L^T - k^2 D^2 Sigma is positive semidefinite
    in exact rational arithmetic, which means the Lean ellipsoid contains the catalogue ellipsoid;
  * rounding of the centre (a0 down, period and parallax + zero-point up), as for the box intervals.
"""
from __future__ import annotations

import math
import os
from fractions import Fraction as Fr
from functools import lru_cache

# DR4 correlation-vector layout (ESA DR4 datamodel, nss_two_body_orbit, bit_index):
# column-major upper triangle, index(i, j) = j*(j-1)/2 + i for i < j; NaN where a parameter is fixed.
CORR_ORDER = {
    "Orbital": ["ra", "dec", "parallax", "pmra", "pmdec", "semi_major_axis", "arg_periastron",
                "pos_ascending_node", "inclination", "eccentricity", "period", "t_periastron"],
    "AstroSpectroSB1": ["ra", "dec", "parallax", "pmra", "pmdec", "semi_major_axis", "arg_periastron",
                        "pos_ascending_node", "inclination", "semi_amplitude_primary",
                        "center_of_mass_velocity", "eccentricity", "period", "t_periastron"],
}

D = 10 ** 9          # GaiaCore.corrD: scale of the centre and of the factor entries
R = 4096             # radius of the z-ball in integer z units (CorrA0.r)
NEWTON = 16          # iterations in GaiaCore.zCap
KYR = 365250000      # GaiaCore.Kyr
CELLS = int(os.environ.get("GAIA_CORR_CELLS", "64"))   # grid cells per axis (n in massFnGtCorr)
CHUNK = 20           # theorems per Lean file (each one evaluates CELLS x CELLS cells)
TACTIC = "decide +kernel"   # the cell loop is evaluated by the kernel; no axioms are added
CHECKER = ("Lean 4 kernel, `decide +kernel`, GaiaCore.massFnGtCorr (sound by "
           "GaiaPhysics.corr_certificate_sound); accepted only if `#print axioms` reports none")
CHUNK_LUM = 10       # luminous: each theorem runs the grid twice (GaiaCore.massGtLumCorr)
CHECKER_LUM = ("Lean 4 kernel, `decide +kernel`, GaiaCore.massGtLumCorr (two runs of massFnGtCorr; sound by "
               "GaiaPhysics.lum_corr_certificate_sound); accepted only if `#print axioms` reports none")
_RIDGES = (Fr(1, 10 ** 9), Fr(1, 10 ** 7), Fr(1, 10 ** 5), Fr(1, 10 ** 3))


def corr_of(vec, order, a, b):
    i, j = sorted((order.index(a), order.index(b)))
    return vec[j * (j - 1) // 2 + i]


def coverage(k: float) -> float:
    """Probability that a 3-dimensional Gaussian lies within Mahalanobis distance k."""
    return math.erf(k / math.sqrt(2)) - math.sqrt(2 / math.pi) * k * math.exp(-k * k / 2)


def assumptions(k: float) -> str:
    return ("Kepler's third law; luminous primary traces the photocentre; dark companion; "
            "true (a0, period, parallax) lie inside the joint k-sigma error ellipsoid given by the catalogue "
            "errors and the catalogue correlation coefficients (Mahalanobis distance <= k; for Gaussian errors "
            f"that region holds {100 * coverage(k):.1f}% at k={k:g}, against "
            f"{100 * math.erf(k / math.sqrt(2)):.2f}% per parameter for a k-sigma interval), which lies inside "
            "the per-parameter k-sigma box; the catalogue correlation matrix and the layout of its correlation "
            "vector are trusted as published; the integer ellipsoid handed to Lean was checked in exact rational "
            "arithmetic (Python, not Lean) to contain the catalogue ellipsoid; "
            "parallax zero-point within the stated allowance")


def rhos(r):
    """(rho_a0_period, rho_a0_parallax, rho_period_parallax) for one row, or a skip reason (str)."""
    vec = getattr(r, "correlations", None)
    if vec is None or isinstance(vec, (float, int, str)):
        return "no correlation vector in this snapshot (fetch table 'bh' again to get bit_index and correlations)"
    st = str(getattr(r, "solution_type", "")).strip()
    order = CORR_ORDER.get(st)
    if not order:
        return f"no correlation-vector layout known for solution_type {st!r}"
    try:
        vec = [float(x) for x in vec]
    except (TypeError, ValueError):
        return "correlation vector is not numeric"
    if len(vec) != len(order) * (len(order) - 1) // 2:
        return f"correlation vector has {len(vec)} entries, expected {len(order) * (len(order) - 1) // 2} for {st}"
    out = (corr_of(vec, order, "semi_major_axis", "period"), corr_of(vec, order, "semi_major_axis", "parallax"),
           corr_of(vec, order, "period", "parallax"))
    if any(math.isnan(x) or abs(x) >= 1 for x in out):
        return "a needed correlation coefficient is missing or not inside (-1, 1)"
    return out


def _det(m):
    if len(m) == 1:
        return m[0][0]
    if len(m) == 2:
        return m[0][0] * m[1][1] - m[0][1] * m[1][0]
    return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))


def psd(m) -> bool:
    """Exact test: a symmetric 3x3 matrix is positive semidefinite iff all 7 principal minors are >= 0."""
    for idx in ((0,), (1,), (2,), (0, 1), (0, 2), (1, 2), (0, 1, 2)):
        if _det([[m[i][j] for j in idx] for i in idx]) < 0:
            return False
    return True


def _chol(s):
    low = [[0.0] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(i + 1):
            v = s[i][j] - sum(low[i][t] * low[j][t] for t in range(j))
            if i == j:
                if not v > 0:
                    return None
                low[i][i] = math.sqrt(v)
            else:
                low[i][j] = v / low[j][j]
    return low


def factor(sig, rho, k):
    """Integer lower-triangular L (rows a0, period, parallax) with R^2 L L^T - k^2 D^2 Sigma positive
    semidefinite, verified exactly; None if the catalogue matrix is not positive definite or no
    rounding passes. sig: 1-sigma errors as Fractions (micro-arcsec, micro-days, micro-arcsec);
    rho: (a0-period, a0-parallax, period-parallax) as Fractions; k: Fraction."""
    c = [[Fr(1), rho[0], rho[1]], [rho[0], Fr(1), rho[2]], [rho[1], rho[2], Fr(1)]]
    target = [[k * k * D * D * sig[i] * sig[j] * c[i][j] for j in range(3)] for i in range(3)]
    for ridge in _RIDGES:
        low = _chol([[float(target[i][j] * ((1 + ridge) if i == j else 1)) / (R * R) for j in range(3)]
                     for i in range(3)])
        if low is None:
            return None
        L = [[(max(math.ceil(low[i][j]), 1) if i == j else round(low[i][j])) if j <= i else 0 for j in range(3)]
             for i in range(3)]
        llt = [[sum(L[i][t] * L[j][t] for t in range(3)) for j in range(3)] for i in range(3)]
        if psd([[R * R * llt[i][j] - target[i][j] for j in range(3)] for i in range(3)]):
            return L
    return None


# ---------------------------------------------------------------- Python mirror of GaiaCore.Corr

def _edge(i: int, n: int) -> int:
    return (2 * R * i) // n - R


def _sqmin(lo: int, hi: int) -> int:
    return 0 if lo <= 0 <= hi else min(lo * lo, hi * hi)


def _cap(m: int) -> int:
    """GaiaCore.zCap R m: Newton iterations from above towards sqrt(R^2 - m)."""
    q, s = max(R * R - m, 0), R
    for _ in range(NEWTON):
        s = (s * s + q + 2 * s - 1) // (2 * s) if s else 0
    return s


def f_lower(g: dict, n: int):
    """Smallest value over all cells that meet the ball of aN^3 Kyr^2 D^2 / (pN^3 qN^2), as (num, den):
    `massFnGtCorr g n tNum tDen` is true exactly when tNum/tDen is below it. (0, 1) if a cell fails
    one of the side conditions. Same integer arithmetic as GaiaCore.corrCellOk."""
    best = None
    box_a, box_q, box_p = D * g["a0Lo"], D * g["periodHi"], D * g["plxHi"]
    for i in range(n):
        lo1, hi1 = _edge(i, n), _edge(i + 1, n)
        s1 = _sqmin(lo1, hi1)
        aN = max(g["a0C"] + min(g["l11"] * lo1, g["l11"] * hi1), box_a)
        q1 = g["perC"] + max(g["l21"] * lo1, g["l21"] * hi1)
        p1 = g["plxC"] + max(g["l31"] * lo1, g["l31"] * hi1)
        for j in range(n):
            lo2, hi2 = _edge(j, n), _edge(j + 1, n)
            m = s1 + _sqmin(lo2, hi2)
            if R * R < m:
                continue
            s = _cap(m)
            qN = min(q1 + max(g["l22"] * lo2, g["l22"] * hi2), box_q)
            pN = min(p1 + max(g["l32"] * lo2, g["l32"] * hi2) + g["l33"] * s, box_p)
            if not (R * R <= s * s + m and aN >= 0 and pN > 0 and qN > 0):
                return 0, 1
            num, den = aN ** 3 * KYR ** 2 * D ** 2, pN ** 3 * qN ** 2
            if best is None or num * best[1] < best[0] * den:
                best = (num, den)
    return best if best is not None else (0, 1)


@lru_cache(maxsize=8192)
def geometry(a0, ea0, per, eper, plx, eplx, rho_ap, rho_ax, rho_px, k, bias, n):
    """Integer certificate inputs for one star, or a skip reason (str). Values in mas and days as
    catalogued; rho_ap = corr(a0, period), rho_ax = corr(a0, parallax), rho_px = corr(period, parallax);
    bias = parallax zero-point allowance already resolved (mas)."""
    if not (ea0 > 0 and eper > 0 and eplx > 0):
        return "a catalogue error is zero or negative; no error ellipsoid"
    kf = Fr(k)
    L = factor((Fr(ea0) * 1000, Fr(eper) * 10 ** 6, Fr(eplx) * 1000), (Fr(rho_ap), Fr(rho_ax), Fr(rho_px)), kf)
    if L is None:
        return "catalogue correlation matrix of (a0, period, parallax) is not positive definite"
    g = {"a0C": math.floor(Fr(a0) * 1000 * D), "perC": math.ceil(Fr(per) * 10 ** 6 * D),
         "plxC": math.ceil((Fr(plx) + Fr(bias)) * 1000 * D),
         "l11": L[0][0], "l21": L[1][0], "l22": L[1][1], "l31": L[2][0], "l32": L[2][1], "l33": L[2][2], "r": R,
         # the k-sigma box, exactly as in the box certificate (GaiaCore.OrbitA0)
         "a0Lo": max(math.floor((a0 - k * ea0) * 1000), 0),
         "plxHi": math.ceil((plx + bias + k * eplx) * 1000),
         "periodHi": math.ceil((per + k * eper) * 1_000_000)}
    g["f_lo"] = f_lower(g, n)
    g["n"] = n
    return g


def for_row(r, a0, ea0, per, eper, plx, eplx, k, bias, n=None):
    rr = rhos(r)
    if isinstance(rr, str):
        return rr
    return geometry(float(a0), float(ea0), float(per), float(eper), float(plx), float(eplx),
                    rr[0], rr[1], rr[2], float(k), float(bias), int(n or CELLS))


def ok(g: dict, tn: int, td: int) -> bool:
    """Python's evaluation of massFnGtCorr g n tn td."""
    num, den = g["f_lo"]
    return g["n"] > 0 and td > 0 and tn * den < num * td


def lean_expr(g: dict, tn: int, td: int) -> str:
    p = lambda v: f"({v})" if v < 0 else str(v)   # noqa: E731
    return ("massFnGtCorr { " + f"a0C := {p(g['a0C'])}, perC := {p(g['perC'])}, plxC := {p(g['plxC'])}, "
            f"l11 := {p(g['l11'])}, l21 := {p(g['l21'])}, l22 := {p(g['l22'])}, l31 := {p(g['l31'])}, "
            f"l32 := {p(g['l32'])}, l33 := {g['l33']}, r := {g['r']}, a0Lo := {g['a0Lo']}, "
            f"plxHi := {g['plxHi']}, periodHi := {g['periodHi']}" + " } " + f"{g['n']} {tn} {td}")


def ok_lum(g: dict, t: int, ml: int, mh: int, b: int) -> bool:
    """Python's evaluation of massGtLumCorr g n t ml mh b (t, ml, mh, b in thousandths)."""
    return (t > 0 and ml <= mh and ok(g, t ** 3, 1000 * (ml + t) ** 2)
            and ok(g, (mh + t) * b ** 3, 1000 ** 4))


def lean_expr_lum(g: dict, t: int, ml: int, mh: int, b: int) -> str:
    """massGtLumCorr on the same ellipsoid structure as lean_expr."""
    head = lean_expr(g, 0, 1)
    tail = f" {g['n']} 0 1"
    if not (head.startswith("massFnGtCorr { ") and head.endswith(tail)):
        raise RuntimeError("unexpected massFnGtCorr expression layout")
    return "massGtLumCorr" + head[len("massFnGtCorr"):-len(tail)] + f" {g['n']} {t} {ml} {mh} {b}"


def summary(g: dict) -> dict:
    num, den = g["f_lo"]
    return {"cells_per_axis": g["n"], "f_lower_bound_msun": round(num / den, 4) if den else None,
            "factor": [[g["l11"]], [g["l21"], g["l22"]], [g["l31"], g["l32"], g["l33"]]],
            "scale_D": D, "ball_radius": R}
