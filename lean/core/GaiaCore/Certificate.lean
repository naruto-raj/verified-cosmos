/-!
# GaiaCore.Certificate

Decidable certificates for claims about Gaia astrometric orbits.

Everything here is plain Lean 4 core (no Mathlib) so that each certificate is
checked by the kernel with `decide`: no compiled code, no floating point.

## Units (all scaled to natural numbers / integers)
* Thiele–Innes elements A B F G, parallax: micro-arcseconds (µas)
* Period: 1e-6 days (µd)

## Physics (stated here, proved in `GaiaPhysics.MassFunction`)
* photocentre semi-major axis a₀ satisfies a₀² ≥ u, where u = (A²+B²+F²+G²)/2
* a₁ [AU] = a₀ / ϖ, and the astrometric mass function f = a₁³ / P[yr]²
* f ≤ M₂ for a dark companion (so f > T ⇒ M₂ > T)

A certificate is a lower bound: if `massFnGt o T = true` then, for every
value of A B F G inside their intervals, every ϖ ≤ plxHi and every P ≤ periodHi,
f > T. The condition checked is
  (S/2)³ · Tden² · Kyr⁴ > Tnum² · ϖ⁶ · P⁴,   with S = Σ min x² over each interval
which is f² > T² after clearing denominators (Kyr = 365.25e6 µd per year).
-/

namespace GaiaCore

/-- A closed interval of scaled integers. -/
structure Iv where
  lo : Int
  hi : Int
  deriving Repr

/-- Smallest value of x² for x in the interval (0 if the interval contains 0). -/
def Iv.sqMin (x : Iv) : Nat :=
  if x.lo ≤ 0 ∧ 0 ≤ x.hi then 0
  else min (x.lo.natAbs ^ 2) (x.hi.natAbs ^ 2)

/-- An astrometric orbit solution with conservative bounds. -/
structure Orbit where
  A : Iv
  B : Iv
  F : Iv
  G : Iv
  plxHi : Nat     -- upper bound on parallax, µas (must be > 0)
  periodHi : Nat  -- upper bound on period, µd (must be > 0)
  deriving Repr

/-- µd per Julian year. -/
def Kyr : Nat := 365250000

/-- Lower bound on 2·u (in µas²). -/
def Orbit.twoU (o : Orbit) : Nat :=
  o.A.sqMin + o.B.sqMin + o.F.sqMin + o.G.sqMin

/-- Certificate: astrometric mass function exceeds tNum/tDen solar masses.
    (twoU/2)³ · tDen² · Kyr⁴ > tNum² · plx⁶ · P⁴  ⇔  twoU³ · tDen² · Kyr⁴ > 8 · tNum² · plx⁶ · P⁴ -/
def massFnGt (o : Orbit) (tNum tDen : Nat) : Bool :=
  o.plxHi > 0 && o.periodHi > 0 && tDen > 0 &&
  decide (o.twoU ^ 3 * tDen ^ 2 * Kyr ^ 4 > 8 * tNum ^ 2 * o.plxHi ^ 6 * o.periodHi ^ 4)

/-! Sanity checks the kernel runs on every build. -/

-- interval straddling zero gives no lower bound on x²
example : (Iv.mk (-5) 7).sqMin = 0 := by decide
-- interval away from zero uses the endpoint nearest zero
example : (Iv.mk (-9) (-4)).sqMin = 16 := by decide

/-! ## Certificate from the photocentre semi-major axis a₀ (DR4 `Orbital` solutions)

f = (a₀/ϖ)³ / P[yr]² > T  ⇔  a₀³ · Kyr² · Tden > Tnum · ϖ³ · P²
(a₀ and ϖ in the same unit, so the unit cancels; P in µd.)
Uses a lower bound on a₀ and upper bounds on ϖ and P. -/

structure OrbitA0 where
  a0Lo : Nat      -- lower bound on photocentre semi-major axis, µas
  plxHi : Nat     -- upper bound on parallax, µas
  periodHi : Nat  -- upper bound on period, µd
  deriving Repr

def massFnGtA0 (o : OrbitA0) (tNum tDen : Nat) : Bool :=
  o.plxHi > 0 && o.periodHi > 0 && tDen > 0 &&
  decide (o.a0Lo ^ 3 * Kyr ^ 2 * tDen > tNum * o.plxHi ^ 3 * o.periodHi ^ 2)

-- sanity: a0 = 3 mas, plx = 0.5 mas, P = 1 yr gives f = 216 > 3
example : massFnGtA0 ⟨3000, 500, 365250000⟩ 3 1 = true := by decide
-- and f = 216 is not > 300
example : massFnGtA0 ⟨3000, 500, 365250000⟩ 300 1 = false := by decide

/-! ## Luminous-companion certificate (no "dark companion" assumption)

If the companion emits a fraction β ≤ βmax of the light and holds a fraction
B = M₂/(M₁+M₂) of the mass, the photocentre orbit is a·|B − β| ≤ a·max(B, βmax).
Supposing M₂ ≤ T leads to a contradiction when the measured photocentre
"mass function" f₀ = a₀³/P² exceeds BOTH
  (dark-like branch)    T · (T/(M₁lo + T))²
  (luminous branch)     (M₁hi + T) · βmax³
(proved over ℝ in `GaiaPhysics.Luminous.companion_gt_luminous`).

Masses and βmax are given in thousandths (t = 1000·T, ml = 1000·M₁lo, mh = 1000·M₁hi,
b = 1000·βmax); a₀, ϖ in µas; P in µd. Cleared of denominators:
  a₀³·Kyr²·1000·(ml+t)² > t³·ϖ³·P²
  a₀³·Kyr²·1000⁴        > (mh+t)·b³·ϖ³·P²
-/

def massGtLum (o : OrbitA0) (t ml mh b : Nat) : Bool :=
  o.plxHi > 0 && o.periodHi > 0 && t > 0 && ml ≤ mh &&
  decide (o.a0Lo ^ 3 * Kyr ^ 2 * 1000 * (ml + t) ^ 2 > t ^ 3 * o.plxHi ^ 3 * o.periodHi ^ 2) &&
  decide (o.a0Lo ^ 3 * Kyr ^ 2 * 1000 ^ 4 > (mh + t) * b ^ 3 * o.plxHi ^ 3 * o.periodHi ^ 2)

-- sanity: f₀ = 216 (a₀ = 3 mas, ϖ = 0.5 mas, P = 1 yr); T = 3, M₁ ∈ [20, 40], βmax = 0.3
-- dark branch 3·(3/23)² ≈ 0.05 < 216; luminous branch 43·0.027 ≈ 1.16 < 216  ⇒ true
example : massGtLum ⟨3000, 500, 365250000⟩ 3000 20000 40000 300 = true := by decide
-- a bright enough companion (βmax = 1) breaks it: 43·1 = 43 < 216 still true, so raise T to 200:
-- luminous branch (40+200)·1 = 240 > 216 ⇒ false
example : massGtLum ⟨3000, 500, 365250000⟩ 200000 20000 40000 1000 = false := by decide

/-! ## Spectroscopic certificate (radial-velocity orbit of the primary)

No parallax, no astrometry and no "dark companion" assumption. For a single-lined
spectroscopic orbit of the primary the spectroscopic mass function is
  f_s = K₁³ · P · (1 − e²)^(3/2) / c = (M₂ · sin i)³ / (M₁ + M₂)² ≤ M₂,    c = 2π·G·M☉
(K₁ velocity semi-amplitude of the primary, P period, e eccentricity, i inclination),
so f_s > T ⇒ M₂ > T (proved over ℝ in `GaiaPhysics.spec_certificate_sound`).

Units: K₁ in m/s, P in µd, e in units of 1e-6. In these units
c = 2π·GM☉ / (86400 s/d) · 1e6 µd/d ≈ 9.65112e21; `specC` is an upper bound on it
(GM☉ ≤ 1.32712442099e20 m³/s² gives 9.6511212e21).

Uses lower bounds on K₁ and P and an upper bound on e. Squared, to avoid the square root:
  T² · c² < K₁⁶ · P² · (1 − e²)³
  tNum² · specC² · 1e36 < kLo⁶ · periodLo² · (1e12 − eccHi²)³ · tDen²
-/

structure OrbitSB1 where
  kLo : Nat       -- lower bound on the primary's velocity semi-amplitude K₁, m/s
  periodLo : Nat  -- lower bound on period, µd
  eccHi : Nat     -- upper bound on eccentricity, units of 1e-6 (must be < 1000000)
  deriving Repr

/-- Upper bound on 2π·GM☉ in (m/s)³ · µd per solar mass. -/
def specC : Nat := 9651125 * 10 ^ 15

def massFnSpecGt (o : OrbitSB1) (tNum tDen : Nat) : Bool :=
  o.kLo > 0 && o.periodLo > 0 && tDen > 0 && decide (o.eccHi < 1000000) &&
  decide (tNum ^ 2 * specC ^ 2 * 10 ^ 36
    < o.kLo ^ 6 * o.periodLo ^ 2 * (10 ^ 12 - o.eccHi ^ 2) ^ 3 * tDen ^ 2)

-- sanity: K₁ = 100 km/s, P = 10 d, circular: f_s = 1e6 · 10 / 9651125 ≈ 1.036
example : massFnSpecGt ⟨100000, 10000000, 0⟩ 1 1 = true := by decide
example : massFnSpecGt ⟨100000, 10000000, 0⟩ 2 1 = false := by decide
-- e = 0.6 lowers it by (1 − 0.36)^(3/2) = 0.512, to about 0.53
example : massFnSpecGt ⟨100000, 10000000, 600000⟩ 1 1 = false := by decide
-- an eccentricity bound that reaches 1 certifies nothing
example : massFnSpecGt ⟨100000, 10000000, 1000000⟩ 0 1 = false := by decide

end GaiaCore
