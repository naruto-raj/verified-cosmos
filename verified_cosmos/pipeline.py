"""The two pipelines (fetch, certify), instrumented with stage events.

Used by the vcosmos CLI; every run is logged to ledger/events.sqlite.
"""
from __future__ import annotations

import hashlib
from fractions import Fraction

import pandas as pd

from . import certify, data, events, ledger
from . import corr as corr_mod


def assumptions_lum(k: float | None = None, m1_scale: bool = False, flux_zero: bool = False,
                    m1_free: bool | None = None, corr: bool = False) -> str:
    """Assumptions text of a luminous-mode claim. ESA's m1_lower..m1_upper is the 16-84% interval of an
    isochrone-model mass and fluxratio_upper is the largest flux ratio a main-sequence companion allows
    (0: none is compatible); neither is a measurement, and only a0, parallax and period are k-sigma."""
    if flux_zero:
        flux = ("dark companion: ESA fluxratio_upper = 0 (ESA finds no main-sequence companion compatible), "
                "so no companion light is allowed for")
    else:
        flux = ("companion light fraction beta <= ESA fluxratio_upper (the largest ratio a main-sequence "
                "companion allows: a model inference, not a measured limit; where it is 0 the companion is "
                "in effect assumed dark)")
    if m1_scale:
        m1 = (f"primary mass within ESA's 16-84% range m1_lower..m1_upper widened {max(k, 1.0):g}-fold about its "
              "midpoint, lower end clipped at 0 (a convention: the mass is an isochrone-model estimate, "
              "not Gaussian)")
    else:
        m1 = ("primary mass within ESA's 16-84% range m1_lower..m1_upper, used as hard limits "
              "(NOT widened with k; isochrone-model dependent)")
    free = {True: " This certificate also holds with no lower limit on the primary mass.",
            False: " This certificate depends on the primary-mass lower limit."}.get(m1_free, "")
    return ("Kepler's third law; photocentre orbit = a*|B - beta| (mass fraction B, light fraction beta); "
            f"{flux}; {m1}; "
            + ("true (a0, period, parallax) inside the joint k-sigma error ellipsoid given by the catalogue errors "
               "and catalogue correlation coefficients (Mahalanobis distance <= k; for Gaussian errors that region "
               f"holds {100 * corr_mod.coverage(k):.1f}% at k={k:g}), which lies inside the per-parameter k-sigma "
               "box; the correlation matrix and the layout of its vector are trusted as published; the integer "
               "ellipsoid handed to Lean was checked in exact rational arithmetic (Python, not Lean) to contain "
               "the catalogue ellipsoid; a0 > 0; " if corr and k is not None else
               "true a0, parallax and period within k-sigma (errors treated independently); ")
            + "parallax zero-point within the allowance."
            + ("" if flux_zero else " The companion is NOT assumed dark.") + free)


ASSUMPTIONS_LUM = assumptions_lum()      # generic text for max_bound and scan (hard primary-mass limits)
ASSUMPTIONS = ("Kepler's third law; luminous primary traces the photocentre; dark companion; "
               "true values lie within k-sigma of the catalogue values (errors treated independently); "
               "parallax zero-point within the stated allowance")
ASSUMPTIONS_TWOSTAR = ("Kepler's third law; photocentre orbit = a*|B - beta| (mass fraction B, light fraction beta of "
                       "the companion); the companion is one or two stars; Assumption A: a companion star at least "
                       "as massive as the visible star is at least as bright per unit mass in the G band (true for "
                       "main-sequence stars beside a main-sequence primary; it can FAIL when the visible star is "
                       "evolved: giant, hot subdwarf); primary mass at most the stated upper limit (ESA's 16-84% "
                       "isochrone range widened k-fold about its midpoint: a convention, not Gaussian); true a0, "
                       "parallax and period within k-sigma (errors treated independently); parallax zero-point "
                       "within the allowance. NOT excluded: three or more stars, white-dwarf or neutron-star "
                       "pairs, luminous companions that violate A. This is not a mass limit on the companion.")
CHECKER_TWOSTAR = ("Lean 4 kernel, `decide`, GaiaCore.massFnGtA0 with threshold = primary-mass upper limit "
                   "(sound by GaiaPhysics.two_star_excluded); accepted only if `#print axioms` reports none")
CHECKER_TWOSTAR_REF = ("Lean 4 kernel, `decide`, GaiaCore.massFnGtA0 with threshold = max(primary-mass upper limit, "
                       "twice the reference mass) (sound by GaiaPhysics.two_star_excluded_ref); accepted only if "
                       "`#print axioms` reports none")
ASSUMPTIONS_TWOSTAR_FLOOR = ("Kepler's third law; photocentre orbit = a*|B - beta| (mass fraction B, light fraction beta "
                             "of the companion); the companion is one or two stars, each no fainter in the G band than "
                             "the main-sequence floor MainSeqLike relative to the visible star (mass M1, light L1): a "
                             "star of at least M1 is at least as bright per unit mass; a star of at most M1 is no "
                             "brighter per unit mass; a star of at least 0.5, 0.6, 0.7, 0.8, 0.9 M1 emits at least "
                             "0.5^6, 0.6^6, 0.7^6, 0.8^6, 0.9^6 of L1. This assumes the visible star is on the main "
                             "sequence: it can FAIL if the visible star has evolved (it is then brighter than a "
                             "main-sequence star of its mass) and for pre-main-sequence or stripped companions. "
                             "Primary mass at most the stated upper limit (ESA's 16-84% isochrone range widened k-fold "
                             "about its midpoint: a convention, not Gaussian); true a0, parallax and period within "
                             "k-sigma (errors treated independently); parallax zero-point within the allowance. NOT "
                             "excluded: three or more stars, white-dwarf or neutron-star pairs. This is not a mass "
                             "limit on the companion.")
CHECKER_TWOSTAR_FLOOR = ("Lean 4 kernel, `decide`, GaiaCore.massFnGtA0 with threshold = 2/5 of the primary-mass upper "
                         "limit (sound by GaiaPhysics.two_star_excluded_floor); accepted only if `#print axioms` "
                         "reports none")


def assumptions_twostar_ref(ref_mass: float) -> str:
    """Assumptions text of a twostar claim that uses a reference mass (Assumption R)."""
    return ("Kepler's third law; photocentre orbit = a*|B - beta| (mass fraction B, light fraction beta of the "
            f"companion); the companion is one or two stars; Assumption R with reference mass Mr = {ref_mass:g} "
            "Msun: every companion star heavier than Mr is at least as bright per unit mass in the G band as "
            "(light of the visible star)/Mr. R must be justified per star, outside this certificate, in one of "
            "two ways: mass cap (no main-sequence companion star can be heavier than Mr, e.g. it is coeval with "
            "an evolved visible star whose initial mass is below Mr and has not gained mass) or light (the "
            "visible star is no brighter than a main-sequence star of mass Mr). Primary mass at most the stated "
            "upper limit (ESA's 16-84% isochrone range widened k-fold about its midpoint: a convention, not "
            "Gaussian); true a0, parallax and period within k-sigma (errors treated independently); parallax "
            "zero-point within the allowance. NOT excluded: three or more stars, white-dwarf or neutron-star "
            "pairs, two stars of mass up to Mr each if they are unusually faint, companions that violate R. "
            "This is not a mass limit on the companion.")
ASSUMPTIONS_SPEC = ("Two-body Keplerian orbit; semi_amplitude_primary is the velocity semi-amplitude of the "
                    "primary alone (single-lined: the companion's light does not bias the measured velocities); "
                    "true K1, period and eccentricity lie within k-sigma of the catalogue values (errors treated "
                    "independently); 2*pi*G*Msun is at most GaiaCore.specC. No parallax, distance or inclination "
                    "is used (sin i <= 1), and the companion is NOT assumed dark.")
CHECKER_SPEC = ("Lean 4 kernel, `decide`, GaiaCore.massFnSpecGt (sound by GaiaPhysics.spec_certificate_sound); "
                "accepted only if `#print axioms` reports none")


def _flags_from(frame: pd.DataFrame) -> dict[int, str]:
    if "refute_reason" not in frame.columns:
        return {}
    return {int(sid): str(rr).strip() for sid, rr in zip(frame.source_id, frame.refute_reason)
            if rr is not None and str(rr).strip() not in ("", "nan", "None")}


def catalogue_flags(df: pd.DataFrame, name: str) -> dict[int, str]:
    """ESA flags (refute_reason) for these stars: from this snapshot, else from any other
    local snapshot of a table that carries them (e.g. bh_two_body_orbit)."""
    own = _flags_from(df)
    if "refute_reason" in df.columns:
        return own
    ids, out = set(int(x) for x in df.source_id), {}
    for man_path in data.DATA.glob("*.json"):
        other = man_path.stem
        if other == name:
            continue
        try:
            frame, _ = data.load(other)
        except Exception:  # noqa: BLE001
            continue
        for sid, rr in _flags_from(frame).items():
            if sid in ids:
                out[sid] = f"{rr} (via {other})"
    return out


def fetch(name: str, table: str = data.NSS_TABLE, where: str | None = None,
          limit: int | None = None) -> dict:
    with events.run("fetch", name, {"table": table, "where": where, "limit": limit}) as r:
        r.start("probe")
        r.start("query")
        man = data.fetch_nss(name, where, limit, table)  # probe + async query inside
        r.done("probe")
        r.done("query", rows=man["rows"])
        r.start("snapshot")
        r.done("snapshot", rows=man["rows"], sha256=man["sha256"])
        r.summary = {"rows": man["rows"], "sha256": man["sha256"], "table": table}
    return man


def certify_dataset(name: str, threshold: float = 3.0, k: float = 3.0, plx_bias: float = 0.05,
                    verbose: bool = False, mode: str = "dark", corr: bool = False,
                    m1_hard: bool = False, ref_mass: float | None = None,
                    ms_floor: bool = False) -> dict:
    k, plx_bias = float(k), float(plx_bias)   # k=3 and k=3.0 must give one claim id and one Lean module
    T = Fraction(threshold).limit_denominator(1000)
    if mode not in ("dark", "luminous", "spectro", "twostar"):
        raise ValueError("mode must be 'dark', 'luminous', 'spectro' or 'twostar'")
    corr = bool(corr)
    if corr and mode not in ("dark", "luminous"):
        raise ValueError("corr=True (correlation-aware intervals) is only implemented for mode='dark' "
                         "and mode='luminous'")
    m1_hard = bool(m1_hard)
    if m1_hard and mode != "luminous":
        raise ValueError("m1_hard=True (primary-mass range as hard limits) only applies to mode='luminous'")
    m1_scale = mode == "luminous" and not m1_hard   # luminous default: range widened k-fold
    if ref_mass is not None:
        if mode != "twostar":
            raise ValueError("ref_mass (reference mass of Assumption R) only applies to mode='twostar'")
        ref_mass = float(ref_mass)
        if not 0 < ref_mass <= 1000:
            raise ValueError("ref_mass must be a positive mass in Msun")
    ms_floor = bool(ms_floor)
    if ms_floor and mode != "twostar":
        raise ValueError("ms_floor=True (main-sequence light floor) only applies to mode='twostar'")
    if ms_floor and ref_mass is not None:
        raise ValueError("ms_floor and ref_mass are alternative assumptions: give one of them")
    run_params = {"T": str(T), "k": k, "plx_bias": plx_bias, "mode": mode, "corr": corr}
    if mode == "luminous":
        run_params["m1_hard"] = m1_hard
    if ref_mass is not None:
        run_params["ref_mass"] = ref_mass
    if ms_floor:
        run_params["ms_floor"] = True
    with events.run("certify", name, run_params) as r:
        r.start("load")
        df, man = data.load(name)
        r.done("load", rows=len(df), sha256=man["sha256"])

        r.start("bound", total=len(df))
        certs = certify.build(df, T, k, plx_bias, mode, corr=corr, m1_scale=m1_scale, ref_mass=ref_mass,
                              ms_floor=ms_floor)
        n_skip = sum(1 for c in certs if c.skip_reason)
        r.done("bound", bounded=len(certs) - n_skip, skipped=n_skip)

        kind = (("MassLumM1kCorr" if m1_scale else "MassLumCorr") if mode == "luminous" and corr
                else ("MassLumM1k" if m1_scale else "MassLum") if mode == "luminous"
                else "MassFnSpec" if mode == "spectro"
                else "TwoStarF" if ms_floor
                else ("TwoStar" if ref_mass is None else "TwoStarR" + f"{ref_mass:g}".replace(".", "p")) if mode == "twostar"
                else "MassFnCorr" if corr else "MassFn")
        tag = (f"{kind}_{man['sha256'][:10]}_T{str(T).replace('/', 'o')}_k{str(k).replace('.', 'p')}"
               f"_zp{str(plx_bias).replace('.', 'p')}" + (f"_n{corr_mod.CELLS}" if corr else ""))
        files = certify.write_lean(certs, tag, (corr_mod.CHUNK_LUM if mode == "luminous" else corr_mod.CHUNK)
                                   if corr else certify.CHUNK)
        r.start("lean", total=len(files), theorems=len(certs) - n_skip)
        verdict = certify.run_lean(files, certs, progress=lambda i, n, c: r.progress("lean", i, n, **c))
        vals = list(verdict.values())
        r.done("lean", certified=vals.count("certified"), rejected=vals.count("rejected"),
               unverified=vals.count("unverified"))

        r.start("xcheck", total=len(certs))
        shas = {f: certify.file_sha(certify.LEAN_CORE / f) for f in files}
        if mode == "luminous" and corr:
            m1_txt = (f"flux bound; primary-mass range widened {max(k, 1.0):g}-fold" if m1_scale
                      else "flux bound, primary-mass range as hard limits")
            stmt = (f"Companion mass > {T} Msun allowing a luminous companion ({m1_txt}) with the orbit "
                    f"at {k}-sigma (joint error ellipsoid with catalogue correlations), "
                    f"parallax zero-point allowance {plx_bias} mas")
        elif mode == "luminous" and m1_scale:
            stmt = (f"Companion mass > {T} Msun allowing a luminous companion (flux bound; primary-mass range "
                    f"widened {max(k, 1.0):g}-fold) with the orbit at {k}-sigma, "
                    f"parallax zero-point allowance {plx_bias} mas")
        elif mode == "luminous":
            # m1_hard=True: wording kept so earlier claim ids stay stable; the assumptions say the range is hard.
            stmt = (f"Companion mass > {T} Msun allowing a luminous companion (flux bound, primary-mass range) "
                    f"at {k}-sigma, parallax zero-point allowance {plx_bias} mas")
        elif mode == "twostar" and ms_floor:
            stmt = (f"Companion is not one or two main-sequence stars (photocentre mass function above 2/5 of the "
                    f"primary-mass upper limit; main-sequence light floor) at {k}-sigma, "
                    f"parallax zero-point allowance {plx_bias} mas")
        elif mode == "twostar" and ref_mass is not None:
            stmt = (f"Companion is not one or two main-sequence stars (photocentre mass function above the "
                    f"primary-mass upper limit and above twice the reference mass {ref_mass:g} Msun) "
                    f"at {k}-sigma, parallax zero-point allowance {plx_bias} mas")
        elif mode == "twostar":
            stmt = (f"Companion is not one or two main-sequence stars (photocentre mass function above the "
                    f"primary-mass upper limit) at {k}-sigma, parallax zero-point allowance {plx_bias} mas")
        elif mode == "spectro":
            stmt = (f"Companion mass > {T} Msun (spectroscopic mass function > {T}, radial-velocity orbit "
                    f"of the primary) at {k}-sigma")
        elif corr:
            stmt = (f"Companion mass > {T} Msun (astrometric mass function > {T}) at {k}-sigma "
                    f"(joint error ellipsoid with catalogue correlations), "
                    f"parallax zero-point allowance {plx_bias} mas")
        else:
            stmt = (f"Companion mass > {T} Msun (astrometric mass function > {T}) at {k}-sigma, "
                    f"parallax zero-point allowance {plx_bias} mas")
        flags = catalogue_flags(df, name)
        rows, conflicts, notes = [], [], []
        for c in certs:
            status = "skipped" if c.skip_reason else verdict[c.full_name]
            if status == "certified" and not c.python_ok:
                status = "conflict"
                conflicts.append(c.source_id)
            if status == "rejected" and c.python_ok:
                notes.append(c.source_id)
            cid = hashlib.sha256(f"{c.source_id}|{stmt}|{man['sha256']}".encode()).hexdigest()[:16]
            rows.append(dict(
                claim_id=cid, source_id=c.source_id,
                kind="two_star_exclusion" if mode == "twostar" else "mass_function_lower_bound",
                statement=stmt + (f" [skipped: {c.skip_reason}]" if c.skip_reason else ""),
                assumptions=(assumptions_lum(k, m1_scale, c.flux_zero, c.m1_free, corr) if mode == "luminous"
                             else ASSUMPTIONS_SPEC if mode == "spectro"
                             else (ASSUMPTIONS_TWOSTAR_FLOOR if ms_floor else ASSUMPTIONS_TWOSTAR if ref_mass is None
                                   else assumptions_twostar_ref(ref_mass))
                             + (f" Threshold used: {c.m1_hi:g} Msun." if c.m1_hi is not None else "")
                             if mode == "twostar"
                             else corr_mod.assumptions(k) if corr else ASSUMPTIONS),
                data_name=man["name"], data_sha256=man["sha256"],
                data_source=man["source"], query=man["query"],
                lean_file=f"lean/core/{c.lean_file}" if c.lean_file else None,
                lean_theorem=c.full_name or None, lean_file_sha256=shas.get(c.lean_file),
                checker=(CHECKER_SPEC if mode == "spectro"
                         else corr_mod.CHECKER_LUM if mode == "luminous" and corr
                         else (CHECKER_TWOSTAR_FLOOR if ms_floor else CHECKER_TWOSTAR if ref_mass is None
                               else CHECKER_TWOSTAR_REF) if mode == "twostar"
                         else corr_mod.CHECKER if corr else certify.CHECKER),
                status=status,
                python_agrees=None if c.skip_reason or status == "unverified"
                else (c.python_ok == (status == "certified")),
                f_estimate=None if pd.isna(c.f_estimate) else c.f_estimate,
                caveats=(f"ESA catalogue flag: {flags[c.source_id]}" if c.source_id in flags else None),
            ))
        caveated = sum(1 for x in rows if x["status"] == "certified" and x["caveats"])
        r.done("xcheck", conflicts=len(conflicts), python_only=len(notes), caveated=caveated)

        r.start("ledger", total=len(rows))
        ledger.record(rows)
        counts = pd.Series([x["status"] for x in rows]).value_counts().to_dict()
        r.done("ledger", written=len(rows))
        r.summary = {"caveated": caveated, "counts": counts, "files": len(files), "sha256": man["sha256"],
                     "conflicts": conflicts[:20]}

    out = {"dataset": name, "params": {**run_params, "T": str(T)},
           "counts": counts, "lean_files": len(files), "conflicts": conflicts,
           "certified_with_caveats": [{"source_id": x["source_id"], "caveat": x["caveats"]}
                                      for x in rows if x["status"] == "certified" and x["caveats"]],
           "certified": [x["source_id"] for x in rows if x["status"] == "certified"]}
    if verbose and "mass_function_astro_lower" in df.columns:
        st = {x["source_id"]: (x["status"], x["f_estimate"]) for x in rows}
        cols = [c for c in ["source_id", "gaia_black_hole_name", "solution_type",
                            "mass_function_astro_lower", "m2_lower", "refute_reason"] if c in df.columns]
        cmp = df[cols].copy()
        cmp["status"] = cmp.source_id.map(lambda s: st[int(s)][0])
        cmp["f_est"] = cmp.source_id.map(lambda s: st[int(s)][1]).round(2)
        out["benchmark"] = cmp.sort_values(["status", "f_est"], ascending=[True, False])
    return out


# ---------------------------------------------------------------- max certified bound per star

MAX_LAST = data.ROOT / "ledger" / "max_bound_last.json"


def _search(row: pd.DataFrame, k: float, plx_bias: float, mode: str, step: Fraction, n_cap: int):
    """Largest n with the certificate passing at T = n*step (Python, exact integers, same
    inequality Lean checks). Monotone in T for every checker. Returns (n, skip_reason)."""
    def ok(n):
        c = certify.build(row, n * step, k, plx_bias, mode)[0]
        return c.python_ok, c.skip_reason
    good, skip = ok(1)
    if skip:
        return 0, skip
    if not good:
        return 0, None
    lo, hi = 1, 2
    while hi <= n_cap and ok(hi)[0]:
        lo, hi = hi, hi * 2
    hi = min(hi, n_cap + 1)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if ok(mid)[0]:
            lo = mid
        else:
            hi = mid
    return lo, None


def _max_bound(name: str, k: float, plx_bias: float, mode: str, step: float) -> dict:
    import json
    import time
    k, plx_bias = float(k), float(plx_bias)
    stepf = Fraction(step).limit_denominator(1000)
    n_cap = int(Fraction(1000) / stepf)
    with events.run("max_bound", name, {"k": k, "plx_bias": plx_bias, "mode": mode, "step": str(stepf)}) as r:
        r.start("load")
        df, man = data.load(name)
        r.done("load", rows=len(df), sha256=man["sha256"])
        r.start("bound", total=len(df))
        found, certs = {}, []
        for i in range(len(df)):
            row = df.iloc[[i]]
            sid = int(row.source_id.iloc[0])
            n, skip = _search(row, k, plx_bias, mode, stepf, n_cap)
            found[sid] = (n, skip)
            if n > 0:
                c = certify.build(row, n * stepf, k, plx_bias, mode)[0]
                nx = certify.build(row, (n + 1) * stepf, k, plx_bias, mode)[0]
                nx.theorem, nx.expect = f"{nx.theorem}_next", False
                certs += [c, nx]
            if (i + 1) % 25 == 0:
                r.progress("bound", i + 1, len(df), with_bound=sum(1 for v in found.values() if v[0]))
        r.done("bound", with_bound=sum(1 for v in found.values() if v[0]),
               skipped=sum(1 for v in found.values() if v[1]))
        tag = (f"MaxB{'Lum' if mode == 'luminous' else 'Dark'}_{man['sha256'][:10]}"
               f"_s{str(stepf).replace('/', 'o')}_k{str(k).replace('.', 'p')}_zp{str(plx_bias).replace('.', 'p')}")
        files = certify.write_lean(certs, tag)
        r.start("lean", total=len(files), theorems=len(certs))
        verdict = certify.run_lean(files, certs, progress=lambda i, n, c: r.progress("lean", i, n, **c)) if certs else {}
        vals = list(verdict.values())
        r.done("lean", certified=vals.count("certified"), rejected=vals.count("rejected"),
               unverified=vals.count("unverified"))
        r.start("xcheck", total=len(df))
        shas = {f: certify.file_sha(certify.LEAN_CORE / f) for f in files}
        by_sid = {}
        for c in certs:
            by_sid.setdefault(c.source_id, []).append(c)
        flags = catalogue_flags(df, name)
        names = dict(zip(df.source_id.astype(int), df["gaia_black_hole_name"])) if "gaia_black_hole_name" in df.columns else {}
        lum = mode == "luminous"
        rows, table = [], []
        for sid, (n, skip) in found.items():
            T = n * stepf
            stmt = (f"Largest certified companion-mass lower bound on a {float(stepf):g} Msun grid: "
                    f"M2 > {float(T):g} Msun"
                    f"{' allowing a luminous companion (flux bound, primary-mass range)' if lum else ' (dark companion)'}"
                    f" at {k}-sigma, parallax zero-point allowance {plx_bias} mas")
            tight = None
            if skip:
                status, c = "skipped", None
                stmt += f" [skipped: {skip}]"
            elif n == 0:
                status, c = "rejected", None
                stmt += f" [no bound >= {float(stepf):g} Msun]"
            else:
                c, nx = by_sid[sid]
                status = verdict.get(c.full_name, "unverified")
                if status == "certified" and not c.python_ok:
                    status = "conflict"
                tight = verdict.get(nx.full_name) == "certified"
                if not tight:
                    stmt += " [grid maximality not confirmed by Lean]"
            cid = hashlib.sha256(f"maxb|{sid}|{stmt.split(':')[0]}|{mode}|{k}|{plx_bias}|{man['sha256']}".encode()).hexdigest()[:16]
            cav = f"ESA catalogue flag: {flags[sid]}" if sid in flags else None
            rows.append(dict(
                claim_id=cid, kind="max_certified_bound", source_id=sid, statement=stmt,
                assumptions=ASSUMPTIONS_LUM if lum else ASSUMPTIONS, data_name=man["name"],
                data_sha256=man["sha256"], data_source=man["source"], query=man["query"],
                lean_file=f"lean/core/{c.lean_file}" if c else None, lean_theorem=c.full_name if c else None,
                lean_file_sha256=shas.get(c.lean_file) if c else None, checker=certify.CHECKER, status=status,
                python_agrees=None if c is None or status == "unverified" else (status == "certified"),
                f_estimate=None if c is None or pd.isna(c.f_estimate) else c.f_estimate,
                caveats=cav, bound=float(T) if status == "certified" else None))
            if status == "certified":
                table.append({"source_id": sid, "name": names.get(sid), "bound_msun": float(T),
                              "grid_max_confirmed": tight, "caveat": cav})
        r.done("xcheck", certified=len(table))
        r.start("ledger", total=len(rows))
        ledger.record(rows)
        r.done("ledger", written=len(rows))
        counts = pd.Series([x["status"] for x in rows]).value_counts().to_dict()
        r.summary = {"counts": counts, "files": len(files), "top": table and max(t["bound_msun"] for t in table)}
    table.sort(key=lambda t: -t["bound_msun"])
    out = {"dataset": name, "params": {"k": k, "plx_bias": plx_bias, "mode": mode, "step": float(stepf)},
           "counts": counts, "lean_theorems": len(certs), "bounds": table, "finished": time.time()}
    MAX_LAST.write_text(json.dumps(out, indent=1, default=str))
    return out


def max_bound(name: str, k: float = 3.0, plx_bias: float = 0.05, mode: str = "dark",
              step: float = 0.1, background: bool = True) -> dict:
    """Per-star largest certified threshold. Runs in the background by default (Lean can exceed
    tool-call timeouts); the result lands in ledger/max_bound_last.json."""
    import json
    import threading
    if mode not in ("dark", "luminous"):
        raise ValueError("mode must be 'dark' or 'luminous'")
    if not background:
        return _max_bound(name, k, plx_bias, mode, step)
    MAX_LAST.write_text(json.dumps({"running": True, "dataset": name, "mode": mode, "k": k}))

    def job():
        try:
            _max_bound(name, k, plx_bias, mode, step)
        except Exception as e:  # noqa: BLE001
            MAX_LAST.write_text(json.dumps({"error": f"{type(e).__name__}: {e}"}))
    threading.Thread(target=job, daemon=True).start()
    return {"started": True, "result_file": str(MAX_LAST)}


# ---------------------------------------------------------------- sensitivity scan for one star

SCAN_LAST = data.ROOT / "ledger" / "scan_last.json"


def _scan(name, source_id, column, values, k, plx_bias, mode, step):
    import json
    import time
    k, plx_bias = float(k), float(plx_bias)
    stepf = Fraction(step).limit_denominator(1000)
    n_cap = int(Fraction(1000) / stepf)
    with events.run("scan", name, {"source_id": str(source_id), "column": column, "values": values,
                                   "k": k, "mode": mode, "step": str(stepf)}) as r:
        r.start("load")
        df, man = data.load(name)
        sids = df.source_id.astype("int64")
        base = df[sids == int(str(source_id))]
        if base.empty and not isinstance(source_id, str):
            # JSON clients may round 19-digit ids to float64; accept only a unique float match
            m = df[sids.astype(float) == float(source_id)]
            base = m if len(m) == 1 else base
        if base.empty:
            raise ValueError(f"source_id {source_id} not in {name}")
        if column not in base.columns:
            raise ValueError(f"column {column} not in {name}")
        catalogue = base[column].iloc[0]
        r.done("load", rows=1)
        source_id = int(base.source_id.iloc[0])
        r.start("bound", total=len(values))
        pts, certs = [], []
        for i, v in enumerate(values):
            row = base.copy()
            row[column] = v
            n, skip = _search(row, k, plx_bias, mode, stepf, n_cap)
            pt = {"value": v, "bound_msun": float(n * stepf), "skip": skip}
            if n > 0:
                c = certify.build(row, n * stepf, k, plx_bias, mode)[0]
                nx = certify.build(row, (n + 1) * stepf, k, plx_bias, mode)[0]
                c.theorem, nx.theorem, nx.expect = f"s{source_id}_p{i}", f"s{source_id}_p{i}_next", False
                certs += [c, nx]
                pt["_c"], pt["_nx"] = c, nx
            pts.append(pt)
        r.done("bound", points=len(pts))
        tag = (f"Scan{'Lum' if mode == 'luminous' else 'Dark'}_{man['sha256'][:10]}_{source_id}_{column}"
               f"_k{str(k).replace('.', 'p')}_zp{str(plx_bias).replace('.', 'p')}")
        files = certify.write_lean(certs, tag)
        r.start("lean", total=len(files), theorems=len(certs))
        verdict = certify.run_lean(files, certs) if certs else {}
        r.done("lean", certified=list(verdict.values()).count("certified"))
        r.start("ledger")
        shas = {f: certify.file_sha(certify.LEAN_CORE / f) for f in files}
        rows = []
        for pt in pts:
            c, nx = pt.pop("_c", None), pt.pop("_nx", None)
            status = "skipped" if pt["skip"] else ("rejected" if c is None else verdict.get(c.full_name, "unverified"))
            pt["status"] = status
            pt["grid_max_confirmed"] = bool(nx) and verdict.get(nx.full_name) == "certified"
            stmt = (f"Sensitivity: with {column} set to {pt['value']} (catalogue {catalogue}), largest certified "
                    f"companion-mass lower bound on a {float(stepf):g} Msun grid: M2 > {pt['bound_msun']:g} Msun"
                    f"{' allowing a luminous companion' if mode == 'luminous' else ' (dark companion)'}"
                    f" at {k}-sigma, parallax zero-point allowance {plx_bias} mas")
            rows.append(dict(
                claim_id=hashlib.sha256(f"scan|{source_id}|{column}|{pt['value']}|{mode}|{k}|{plx_bias}|{man['sha256']}".encode()).hexdigest()[:16],
                kind="sensitivity", source_id=int(source_id), statement=stmt,
                assumptions=(ASSUMPTIONS_LUM if mode == "luminous" else ASSUMPTIONS) + f"; {column} = {pt['value']} (hypothetical)",
                data_name=man["name"], data_sha256=man["sha256"], data_source=man["source"], query=man["query"],
                lean_file=f"lean/core/{c.lean_file}" if c else None, lean_theorem=c.full_name if c else None,
                lean_file_sha256=shas.get(c.lean_file) if c else None, checker=certify.CHECKER, status=status,
                python_agrees=None, f_estimate=None, caveats=None,
                bound=pt["bound_msun"] if status == "certified" else None))
        ledger.record(rows)
        r.done("ledger", written=len(rows))
        r.summary = {"points": len(pts), "certified": sum(1 for p in pts if p["status"] == "certified")}
    out = {"dataset": name, "source_id": int(source_id), "column": column, "catalogue_value": catalogue,
           "params": {"k": k, "plx_bias": plx_bias, "mode": mode, "step": float(stepf)},
           "points": pts, "finished": time.time()}
    SCAN_LAST.write_text(json.dumps(out, indent=1, default=str))
    return out


def scan(name, source_id, column, values, k=3.0, plx_bias=0.05, mode="luminous", step=0.1, background=True):
    """Certified bound for one star as one catalogue input is varied (e.g. m1_lower, fluxratio_upper).
    Each point: Lean proves the bound holds and fails one grid step higher. Background by default."""
    import json
    import threading
    if not background:
        return _scan(name, source_id, column, values, k, plx_bias, mode, step)
    SCAN_LAST.write_text(json.dumps({"running": True}))

    def job():
        try:
            _scan(name, source_id, column, values, k, plx_bias, mode, step)
        except Exception as e:  # noqa: BLE001
            SCAN_LAST.write_text(json.dumps({"error": f"{type(e).__name__}: {e}"}))
    threading.Thread(target=job, daemon=True).start()
    return {"started": True, "result_file": str(SCAN_LAST)}


# ---------------------------------------------------------------- stellar flybys

