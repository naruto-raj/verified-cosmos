"""Data layer: frozen, hashed Parquet snapshots of Gaia tables."""
from __future__ import annotations

import hashlib
import json
import pathlib
from datetime import datetime, timezone

import pandas as pd

ROOT = pathlib.Path(__file__).resolve().parents[1]
DATA = ROOT / "data"
FIXTURES = ROOT / "fixtures"

NSS_TABLE = "gaiadr4.nss_two_body_orbit"
NSS_COLS = [
    "source_id", "solution_type", "mass_function", "parallax", "parallax_error", "period", "period_error",
    "a_thiele_innes", "a_thiele_innes_error", "b_thiele_innes", "b_thiele_innes_error",
    "f_thiele_innes", "f_thiele_innes_error", "g_thiele_innes", "g_thiele_innes_error",
    "semi_major_axis", "semi_major_axis_error",
]
BH_TABLE = "gaiadr4.bh_two_body_orbit"
BH_COLS = [
    "source_id", "gaia_black_hole_name", "solution_type", "parallax", "parallax_error",
    "period", "period_error", "semi_major_axis", "semi_major_axis_error",
    "m2_lower", "mass_function_astro_lower", "refute_reason", "tentative_parallax_bias",
    "m1_lower", "m1_upper", "fluxratio_upper",
    # spectroscopic orbit elements (AstroSpectroSB1 rows, NULL otherwise): radial-velocity semi-amplitude
    # of the primary (km/s) and eccentricity; used by the spectroscopic certificate (certify mode="spectro")
    "eccentricity", "eccentricity_error", "semi_amplitude_primary", "semi_amplitude_primary_error",
    # correlation vector of the orbit solution (layout: verified_cosmos/corr.py CORR_ORDER) and the bit mask
    # of fitted parameters; used by the correlation-aware certificate (certify ... corr=True)
    "bit_index", "correlations",
]
GS_TABLE = "gaiadr4.gaia_source"
GS_COLS = ["source_id", "ra", "dec", "parallax", "parallax_error", "pmra", "pmra_error", "pmdec", "pmdec_error",
           "parallax_pmra_corr", "parallax_pmdec_corr", "pmra_pmdec_corr", "radial_velocity",
           "radial_velocity_error", "phot_g_mean_mag"]
TABLE_COLS = {NSS_TABLE: NSS_COLS, BH_TABLE: BH_COLS, GS_TABLE: GS_COLS}
# Per-star columns joined from gaia_source. The orbit table has no parallax zero-point, so without
# this the certificate falls back to the flat plx_bias allowance while bh_two_body_orbit snapshots
# use ESA's per-star tentative_parallax_bias: the same star could get opposite verdicts.
JOIN_GS = {NSS_TABLE: ("tentative_parallax_bias",)}
# Pseudo-table: astrometric `Orbital` solutions joined with ESA's component masses (nss_masses,
# combination_method ORBITAL_M1) and gaia_source. Pool for dark companions below the black-hole
# range; see fetch_orbit_masses. The column lists were checked against the DR4 archive on 2026-12-05.
MASS_TABLE = "gaiadr4.nss_masses"
ORBM_TABLE = "nss_orbit_masses"
ORBM_ORBIT_COLS = ["source_id", "solution_type", "parallax", "parallax_error", "period", "period_error",
                   "semi_major_axis", "semi_major_axis_error", "significance", "efficiency", "flags",
                   "obj_func_value", "n_significant_periods",
                   # correlation vector and fitted-parameter mask, for the correlation-aware certificate (corr=True)
                   "bit_index", "correlations"]
ORBM_MASS_COLS = ["combination_method", "m1", "m1_lower", "m1_upper", "m1_ref", "m2_lower", "m2_upper",
                  "fluxratio_upper"]
ORBM_GS_COLS = ["tentative_parallax_bias", "phot_g_mean_mag"]
# ESA's own verdict where the source is a row of bh_two_body_orbit (NULL otherwise). refute_reason makes
# luminous mode skip refuted rows, as it does on bh snapshots; confidence_level tells which rows ESA lists.
ORBM_BH_COLS = ["gaia_black_hole_name", "refute_reason", "confidence_level"]


def sha256(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def snapshot(df: pd.DataFrame, name: str, query: str, source: str) -> dict:
    """Freeze a dataframe as data/<name>.parquet with a manifest holding its hash."""
    DATA.mkdir(exist_ok=True)
    path = DATA / f"{name}.parquet"
    df.to_parquet(path, index=False)
    manifest = {
        "name": name,
        "file": path.name,
        "sha256": sha256(path),
        "rows": len(df),
        "query": query,
        "source": source,
        "created_utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
    }
    (DATA / f"{name}.json").write_text(json.dumps(manifest, indent=2))
    return manifest


def _float_list(v):
    """An array cell as a list of floats (masked or missing entries become NaN); None stays None."""
    import numpy as np

    if v is None or isinstance(v, (str, bytes)) or not hasattr(v, "__len__"):
        return None
    return [float(x) for x in np.ma.filled(np.ma.asarray(v, dtype=float), float("nan"))]


def fetch_nss(name: str, where: str | None = None, limit: int | None = None,
              table: str = NSS_TABLE) -> dict:
    """Pull astrometric orbit solutions from the ESA Gaia Archive (TAP, async job)."""
    if table == ORBM_TABLE:
        return fetch_orbit_masses(name, where, limit)
    from astroquery.gaia import Gaia  # imported lazily: only needed for live pulls

    cols = TABLE_COLS.get(table, NSS_COLS)
    body = f"{', '.join(cols)} FROM {table} WHERE parallax > 0"
    if where:
        body += f" AND ({where})"
    extra = JOIN_GS.get(table, ())

    def query(top: int | None) -> str:
        inner = f"SELECT {f'TOP {top} ' if top else ''}{body}"
        if not extra:
            return inner
        # Subquery keeps the caller's WHERE unambiguous (parallax, source_id exist in both tables).
        return (f"SELECT n.*, {', '.join('gs.' + c for c in extra)} FROM ({inner}) AS n "
                f"LEFT JOIN {GS_TABLE} AS gs ON gs.source_id = n.source_id")

    # Probe synchronously first: sync jobs return the server's real error text,
    # async jobs often only report a generic 500.
    try:
        Gaia.launch_job(query(1))
    except Exception as e:  # noqa: BLE001
        raise RuntimeError(f"Probe query failed:\n  {query(1)}\nServer said: {e}\n"
                           f"Run `gaia schema nss` to see DR4's actual table/column names.") from e
    q = query(limit)
    try:
        df = Gaia.launch_job_async(q).get_results().to_pandas()
    except Exception as e:  # noqa: BLE001
        # Async jobs on very large tables can fail with a bare 500; small selections fit a sync job.
        df = Gaia.launch_job(q).get_results().to_pandas()
        if len(df) >= 2000:
            raise RuntimeError(f"async job failed ({e}) and the sync fallback hit its 2000-row cap; "
                               "narrow the selection") from e
        q += "  -- (sync fallback)"
    df.columns = [c.lower() for c in df.columns]
    missing = (set(cols) | set(extra)) - set(df.columns)
    if missing:
        raise RuntimeError(f"{table} lacks expected columns {sorted(missing)}; "
                           "check the DR4 data model and update NSS_COLS")
    for c in df.columns:
        # Array columns (e.g. correlations) arrive as numpy / masked arrays; store plain float lists
        # (masked -> NaN) so the parquet snapshot round-trips them and hashes the values themselves.
        if df[c].dtype == object and df[c].map(lambda v: hasattr(v, "__len__") and not isinstance(v, (str, bytes))).any():
            df[c] = df[c].map(_float_list)
    return snapshot(df, name, q, f"ESA Gaia Archive: {table}")


def fetch_orbit_masses(name: str, where: str | None = None, limit: int | None = None) -> dict:
    """Astrometric `Orbital` solutions joined with ESA's component masses (pseudo-table ORBM_TABLE).

    One row per source: nss_masses rows with combination_method = 'ORBITAL_M1' joined on source_id
    with nss_two_body_orbit rows of solution_type 'Orbital', plus the per-star parallax bias and G
    magnitude from gaia_source. `where` is required (the join has millions of rows) and refers to the
    aliases m (masses) and n (orbit), e.g. "m.m2_lower > 1.4 AND m.fluxratio_upper = 0".
    The snapshot has the columns luminous and twostar certificates need (a0, parallax, period, their
    errors, m1_lower, m1_upper, fluxratio_upper) and the orbit-quality columns. ESA vets only the
    bh_two_body_orbit rows: every claim on this snapshot is conditional on the orbit being real.
    A duplicated source_id is an error, never dropped silently."""
    from astroquery.gaia import Gaia

    if not where or not where.strip():
        raise ValueError("fetch of the orbit+masses join needs a selection, e.g. "
                         "where='m.m2_lower > 1.4 AND m.fluxratio_upper = 0'")
    select = ([f"n.{c}" for c in ORBM_ORBIT_COLS] + [f"m.{c}" for c in ORBM_MASS_COLS]
              + ["m.flag AS mass_flag"] + [f"gs.{c}" for c in ORBM_GS_COLS]
              + [f"b.{c}" for c in ORBM_BH_COLS])
    cond = (f"n.parallax > 0 AND n.solution_type = 'Orbital' AND m.combination_method = 'ORBITAL_M1' "
            f"AND ({where})")

    def query(top: int | None) -> str:
        return (f"SELECT {f'TOP {top} ' if top else ''}{', '.join(select)} FROM {MASS_TABLE} AS m "
                f"JOIN {NSS_TABLE} AS n ON n.source_id = m.source_id "
                f"LEFT JOIN {GS_TABLE} AS gs ON gs.source_id = m.source_id "
                f"LEFT JOIN {BH_TABLE} AS b ON b.source_id = m.source_id WHERE {cond}")

    try:
        Gaia.launch_job(query(1))
    except Exception as e:  # noqa: BLE001
        raise RuntimeError(f"Probe query failed:\n  {query(1)}\nServer said: {e}\n"
                           f"Run `gaia schema masses` and `gaia schema nss` to check the column names.") from e
    q = query(limit)
    try:
        df = Gaia.launch_job_async(q).get_results().to_pandas()
    except Exception as e:  # noqa: BLE001
        df = Gaia.launch_job(q).get_results().to_pandas()
        if len(df) >= 2000:
            raise RuntimeError(f"async job failed ({e}) and the sync fallback hit its 2000-row cap; "
                               "narrow the selection") from e
        q += "  -- (sync fallback)"
    df.columns = [c.lower() for c in df.columns]
    expected = (set(ORBM_ORBIT_COLS) | set(ORBM_MASS_COLS) | {"mass_flag"} | set(ORBM_GS_COLS)
                | set(ORBM_BH_COLS))
    missing = expected - set(df.columns)
    if missing:
        raise RuntimeError(f"orbit+masses join lacks expected columns {sorted(missing)}")
    dup = int(df["source_id"].duplicated().sum())
    if dup:
        raise RuntimeError(f"orbit+masses join returned {dup} duplicated source_id rows; "
                           "narrow the join before certifying (claim ids are per source)")
    for c in df.columns:
        # Array columns (correlations) arrive as numpy / masked arrays; store plain float lists
        # (masked -> NaN), exactly as fetch_nss does, so the snapshot round-trips and corr.py reads them.
        if df[c].dtype == object and df[c].map(lambda v: hasattr(v, "__len__") and not isinstance(v, (str, bytes))).any():
            df[c] = df[c].map(_float_list)
    return snapshot(df, name, q, f"ESA Gaia Archive: {MASS_TABLE} joined with {NSS_TABLE}")


def schema(pattern: str = "nss", release: str = "gaiadr4") -> pd.DataFrame:
    """List tables/columns in the archive whose table name contains `pattern`."""
    from astroquery.gaia import Gaia

    q = (f"SELECT table_name, column_name, unit, datatype FROM tap_schema.columns "
         f"WHERE table_name LIKE '{release}.%{pattern}%' ORDER BY table_name, column_name")
    return Gaia.launch_job(q).get_results().to_pandas()


def load_fixture(name: str = "synthetic_nss") -> dict:
    df = pd.read_csv(FIXTURES / f"{name}.csv")
    src = ("SYNTHETIC test fixture (not real Gaia data)" if name.startswith("synthetic")
           else f"local fixture fixtures/{name}.csv (see its note column)")
    return snapshot(df, name, f"fixtures/{name}.csv", src)


def load(name: str) -> tuple[pd.DataFrame, dict]:
    """Load a snapshot and verify its hash still matches the manifest."""
    manifest = json.loads((DATA / f"{name}.json").read_text())
    path = DATA / manifest["file"]
    if sha256(path) != manifest["sha256"]:
        raise RuntimeError(f"{path.name} changed since it was snapshotted; re-fetch it")
    return pd.read_parquet(path), manifest


def fetch_chunked(name: str, where: str, table: str = "gaiadr4.gaia_source", level: int = 2,
                  progress=None, workers: int = 8) -> dict:
    """Full-sky selection as one sync query per HEALPix pixel (source_id ranges), for scans that
    time out as a single job. A failing range is retried, then split into 4 sub-ranges (twice);
    ranges that still fail are listed in the snapshot's query text, never dropped silently."""
    import time as _t
    from astroquery.gaia import Gaia
    import pandas as pd

    cols = TABLE_COLS.get(table, GS_COLS)
    npix, step = 12 * 4 ** level, 2 ** 35 * 4 ** (12 - level)
    frames, failed = [], []

    def run(a, b, depth):
        q = (f"SELECT {', '.join(cols)} FROM {table} WHERE source_id BETWEEN {a} AND {b - 1} "
             f"AND parallax > 0 AND ({where})")
        for attempt in range(3):
            try:
                df = Gaia.launch_job(q).get_results().to_pandas()
                if len(df) >= 2000:
                    raise RuntimeError("2000-row sync cap")
                frames.append(df)
                return
            except Exception as e:  # noqa: BLE001
                err = e
                _t.sleep(2 * (attempt + 1))
        if depth < 2:
            w = (b - a) // 4
            for j in range(4):
                run(a + j * w, a + (j + 1) * w if j < 3 else b, depth + 1)
        else:
            failed.append((a, b, str(err)[-200:]))

    from concurrent.futures import ThreadPoolExecutor, as_completed
    with ThreadPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(run, i * step, (i + 1) * step, 0) for i in range(npix)]
        for n_done, fut in enumerate(as_completed(futs), 1):
            fut.result()
            if progress:
                progress(n_done, npix, sum(len(f) for f in frames))
    df = pd.concat(frames, ignore_index=True)
    df.columns = [c.lower() for c in df.columns]
    query = (f"SELECT {', '.join(cols)} FROM {table} WHERE parallax > 0 AND ({where})  "
             f"-- run as {npix} sync queries over source_id ranges (HEALPix level {level})"
             + (f"; FAILED source_id ranges (not covered): {[(a, b) for a, b, _ in failed]}" if failed else ""))
    man = snapshot(df, name, query, f"ESA Gaia Archive: {table}")
    if failed:
        man["failed_ranges"] = failed
    return man
