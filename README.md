# verified-cosmos

**Lean-checked lower bounds on the masses of unseen companions in Gaia DR4 binaries.**

This repository reproduces every number in the post
*"I pointed a proof checker at Gaia's black holes. Here is what it could and couldn't prove."*
It takes ESA's Gaia DR4 orbit solutions, pushes each measured quantity to its worst case within its
stated errors, turns "the companion is heavier than T" into one inequality between whole numbers,
and lets the [Lean 4](https://lean-lang.org) kernel decide it. A separate set of theorems, proved
once in Lean with Mathlib, shows that whenever the integer inequality holds, the physical statement
holds for every orbit inside the error bounds.

> Every result here has the form *"if the catalogue orbit is real, then …"*. The proofs make the
> "then" airtight. They say nothing about whether the catalogue inputs are true.

## How the work was done

The work was AI-driven. **Claude** (Anthropic) did the derivations, the coding and the analysis.
**Lean 4 + Mathlib** is what checks it: a statement counts as proved only when Lean's small trusted
kernel has accepted every step, and every certificate is also evaluated independently in Python;
the two must agree. Trust rests on the checker, not on the AI.

## Quick start

```bash
git clone <this repo> && cd verified-cosmos
python -m venv .venv && . .venv/bin/activate && pip install -e .

# 1. Fast check, no Lean needed (~20 s): same integer inequalities, evaluated in Python
vcosmos reproduce --python-only

# 2. The real thing: install Lean (elan), fetch the Mathlib cache, then let Lean decide every certificate
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
(cd lean/physics && lake exe cache get)   # pinned: Lean v4.36.0, Mathlib v4.36.0
vcosmos prove                             # builds the soundness theorems and audits their axioms
vcosmos reproduce                         # regenerates all certificates; Lean decides each one
```

**Run time.** Lean checks certificate files in parallel (half your cores by default, at most 8;
change with `--workers N` or `VC_LEAN_WORKERS`). Each process can use 1-2 GB of memory. Building the
soundness theorems (`vcosmos prove`) takes ~7 min on an Apple-silicon laptop. Nearly all of
`reproduce` is the two correlated neutron-star configs (686 certificates each, a 64 × 64 grid per
certificate): ~1 hour on one core, proportionally less in parallel. `vcosmos reproduce --quick`
skips those two and finishes in a few minutes.

`vcosmos reproduce` checks the SHA-256 of every data snapshot, regenerates the certificates for each
configuration in [`results/configs.json`](results/configs.json), has Lean decide every theorem, and
requires the certified set to match [`results/expected/`](results/expected) exactly. It then prints
the headline numbers. `vcosmos prove` passes only if every theorem uses nothing beyond Lean's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and contains no `sorry`.

## What each number in the post comes from

| Post | Config(s) | Data snapshot |
|---|---|---|
| 23 of 26 named black holes certified above 3 M☉ by at least one method (not BH5, BH13, BH23) | `bh_dark_k3`, `bh_dark_corr_k3`, `bh_lum_k3`, `bh_spec_k3` | `bh_conf1`, `bh_lum`, `bh_rv` |
| 24 / 21 / 21 "not one or two ordinary stars" at 3/4/5 σ, basic assumption | `bh_twostar_k3..5` | `bh_lum` |
| 19 / 16 / 14 under the stricter version (reference mass 1.5 M☉) | `bh_twostar_ref_k3..5` | `bh_lum` |
| Neutron-star funnel: 729 orbits → 77 "not ordinary stars" | `ns_floor_k3` | `ns_pool3` |
| 809741149368202752: not > 1.44 M☉ in the box (k=3), > 1.44 with correlations at k=3, not at matched coverage k=3.44 | `ns_lum_box_k3`, `ns_lumcorr_k3`, `ns_lumcorr_k3p44` | `ns_pool2`, `ns_pool3` |
| Open candidate 1435385118365916672: > 1.44 M☉ (k=3.44, correlated) and not ordinary stars | `ns_lumcorr_k3p44` ∩ `ns_floor_k3` | `ns_pool3` |
| 34 orbits contradicted by Gaia's own RVs | `scripts/rv_contradictions.py` (floating point, live archive, **not** Lean-certified); list in [`results/rv_contradictions_2026-12-05.csv`](results/rv_contradictions_2026-12-05.csv) | live ESA archive |

The intersection of `ns_lumcorr_k3p44` and `ns_floor_k3` has 14 stars; two are outside ESA's
black-hole table. One of them, 3432836796984616320, is dropped because Gaia's own RVs contradict its
orbit (it is in the list of 34). The funnel steps after 77 (35 → 7 → 3) are manual vetting against
ESA's table, orbit-quality columns and the literature, not certificates.

## The certificates and their soundness theorems

| Certificate (`lean/core`) | Soundness theorem (`lean/physics`) | Claim |
|---|---|---|
| `massFnGtA0` | `a0_certificate_sound` | companion mass > T, dark companion, box of k-σ intervals |
| `massGtLum` | `lum_certificate_sound` | companion mass > T allowing companion light up to ESA's `fluxratio_upper` |
| `massFnGtCorr` | `corr_certificate_sound` | as `massFnGtA0`, k-σ joint error ellipsoid with catalogue correlations |
| `massGtLumCorr` | `lum_corr_certificate_sound` | luminous version with correlations |
| `massFnSpecGt` | `spec_certificate_sound` | from the radial-velocity orbit only (no parallax) |
| `massFnGtA0` with a mass-dependent threshold | `two_star_excluded`, `two_star_excluded_ref`, `two_star_excluded_floor` | companion is not one or two main-sequence stars |

Every claim carries its assumptions in plain text (see `vcosmos explain <source_id>`), including:

- **Confidence level.** k-σ per parameter for boxes; a k-σ joint ellipsoid covers less probability
  (k=3: 97.1% vs 99.2% for the 3-σ box). k=3.44 matches the box's coverage.
- **Primary mass.** Luminous claims use ESA's 16–84% isochrone range widened k-fold about its
  midpoint (a convention: the posterior is model-dependent and not Gaussian).
- **"Not ordinary stars" assumption.** A companion star at least as massive as the visible star is at
  least as bright. This fails when the visible star is overluminous for its mass: the three giants
  (BH2, BH3, BH15) and the two hot subdwarfs (BH6, BH10) need a separate argument. The stricter
  `ref_mass` variant does not rely on it.
- **Parallax zero-point.** max(0.05 mas, |ESA tentative_parallax_bias|) added to the parallax upper end.

## Layout

```
lean/core/        GaiaCore: integer certificate checkers (decidable)      + Certs/ (generated)
lean/physics/     GaiaPhysics: soundness theorems over the reals (Mathlib)
verified_cosmos/  snapshot loading, certificate generation, Lean runner, ledger, CLI
data/             frozen Parquet snapshots of the ESA Gaia archive + manifests (query, SHA-256)
results/          configs.json, expected verdicts, the RV-contradiction list
scripts/          rv_contradictions.py
```

Snapshots were taken from the ESA Gaia Archive (gaiadr4) on 4–5 December 2026; each manifest in
`data/` holds the exact ADQL query. Gaia data: ESA/Gaia/DPAC.

## References

- Gaia Collaboration, "Gaia Data Release 4: Dormant black holes discovered in binaries", arXiv:2612.04279
- Andrews, Taggart & Foley 2022, "A Sample of Neutron Star and Black Hole Binaries Detected through Gaia DR3 Astrometry", arXiv:2207.00680
- El-Badry et al. 2024, "A population of neutron star candidates in wide orbits from Gaia astrometry", arXiv:2405.00089
- El-Badry et al. 2026, arXiv:2608.06453

## Licence

MIT. See [LICENSE](LICENSE).
