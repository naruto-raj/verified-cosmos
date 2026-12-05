import GaiaCore.Certificate

/-!
# GaiaCore.Corr

Correlation-aware certificate for the photocentre semi-major axis a₀ (dark companion).

`massFnGtA0` takes a₀ at its k-sigma low end and parallax and period at their k-sigma high
ends at the same time (a box). With the catalogue correlations the joint k-sigma region is
an ellipsoid inside that box. It is handed to Lean as an affine image of a ball:

    D · a₀  ≥ a0C  + l11·z₁
    D · P   ≤ perC + l21·z₁ + l22·z₂
    D · ϖ   ≤ plxC + l31·z₁ + l32·z₂ + l33·z₃        with  z₁² + z₂² + z₃² ≤ r²

(a₀, ϖ in µas, P in µd, D = `corrD`; the factor l is lower triangular, l33 ≥ 0).

`massFnGtCorr c n T` splits the square [-r, r]² of (z₁, z₂) into n × n cells. In a cell
z₁² + z₂² ≥ m, so |z₃| ≤ s for any s with r² ≤ s² + m (the checker validates the s it uses,
so nothing about how s is computed has to be trusted or proved). A cell with m > r² lies
outside the ball and is skipped. In every other cell the mass-function inequality

    T · ϖ³ · P² < a₀³ · Kyr²          (scaled: tNum·pN³·qN² < aN³·Kyr²·tDen·D²)

is checked at the worst corner: a₀ smallest, P and ϖ largest. Each of the three is also
clamped to the k-sigma box (a0Lo, periodHi, plxHi), so this certificate is never weaker
than `massFnGtA0` on the same box.

Soundness over ℝ: `GaiaPhysics.corr_certificate_sound`.
Certificates are proved with `decide +kernel` (kernel evaluation, no axioms).
-/

namespace GaiaCore

/-- Scale of the ellipsoid centre and factor: values are D × (µas or µd). -/
def corrD : Nat := 1000000000

/-- Joint k-sigma ellipsoid of (a₀, P, ϖ) plus the k-sigma box it is clamped to. -/
structure CorrA0 where
  a0C : Int       -- D × lower-rounded a₀ centre (µas)
  perC : Int      -- D × upper-rounded period centre (µd)
  plxC : Int      -- D × upper-rounded (parallax + zero-point allowance) centre (µas)
  l11 : Int
  l21 : Int
  l22 : Int
  l31 : Int
  l32 : Int
  l33 : Nat
  r : Nat         -- radius of the z-ball
  a0Lo : Nat      -- box: lower bound on a₀, µas
  plxHi : Nat     -- box: upper bound on parallax, µas
  periodHi : Nat  -- box: upper bound on period, µd
  deriving Repr

/-- Apply `f` to `n` after the kernel has evaluated `n` (keeps reduction from re-evaluating it). -/
def forceNat {α : Type} : Nat → (Nat → α) → α
  | 0, f => f 0
  | n + 1, f => f (n + 1)

/-- Smallest value of l·z for z in the interval. -/
def linLo (l : Int) (z : Iv) : Int := min (l * z.lo) (l * z.hi)

/-- Largest value of l·z for z in the interval. -/
def linHi (l : Int) (z : Iv) : Int := max (l * z.lo) (l * z.hi)

/-- One Newton step from above towards √q, rounded up. -/
def capStep (q s : Nat) : Nat := (s * s + q + 2 * s - 1) / (2 * s)

def capIter : Nat → Nat → Nat → Nat
  | 0, _, s => s
  | k + 1, q, s => forceNat (capStep q s) (capIter k q)

/-- Candidate bound on |z₃| when z₁² + z₂² ≥ m: about ⌈√(r² − m)⌉. It is only a candidate;
    `corrMassOk` checks r² ≤ s² + m before using it. -/
def zCap (r m : Nat) : Nat := capIter 16 (r * r - m) r

/-- Lower bound on D·a₀ in a cell (never below the box). -/
def CorrA0.aN (c : CorrA0) (z1 : Iv) : Int :=
  max (c.a0C + linLo c.l11 z1) ((corrD : Int) * (c.a0Lo : Int))

/-- Upper bound on D·P in a cell (never above the box). -/
def CorrA0.qN (c : CorrA0) (z1 z2 : Iv) : Int :=
  min (c.perC + linHi c.l21 z1 + linHi c.l22 z2) ((corrD : Int) * (c.periodHi : Int))

/-- Upper bound on D·ϖ in a cell where |z₃| ≤ s (never above the box). -/
def CorrA0.pN (c : CorrA0) (z1 z2 : Iv) (s : Nat) : Int :=
  min (c.plxC + linHi c.l31 z1 + linHi c.l32 z2 + (c.l33 : Int) * (s : Int))
    ((corrD : Int) * (c.plxHi : Int))

/-- The check in one cell, given a bound s on |z₃| (validated by the first conjunct). -/
def corrMassOk (c : CorrA0) (z1 z2 : Iv) (s tNum tDen : Nat) : Bool :=
  decide (c.r ^ 2 ≤ s ^ 2 + (z1.sqMin + z2.sqMin)) &&
  decide (0 ≤ c.aN z1) &&
  decide (0 < c.pN z1 z2 s) &&
  decide (0 < c.qN z1 z2) &&
  decide ((tNum : Int) * c.pN z1 z2 s ^ 3 * c.qN z1 z2 ^ 2
    < c.aN z1 ^ 3 * (Kyr : Int) ^ 2 * (tDen : Int) * (corrD : Int) ^ 2)

/-- A cell passes if it lies outside the ball or the mass check holds on it. -/
def corrCellOk (c : CorrA0) (z1 z2 : Iv) (tNum tDen : Nat) : Bool :=
  decide (c.r ^ 2 < z1.sqMin + z2.sqMin) ||
  forceNat (zCap c.r (z1.sqMin + z2.sqMin)) (fun s => corrMassOk c z1 z2 s tNum tDen)

/-- Grid edge i of n on [-r, r]: edge 0 = -r, edge n = r. -/
def corrEdge (r n i : Nat) : Int := ((2 * r * i / n : Nat) : Int) - (r : Int)

def corrCell (r n i : Nat) : Iv := ⟨corrEdge r n i, corrEdge r n (i + 1)⟩

/-- `p i` holds for every i < n. -/
def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, p => p k && allBelow k p

/-- Certificate: for every point of the ellipsoid (intersected with the box) the astrometric
    mass function exceeds tNum/tDen solar masses. n = grid cells per axis. -/
def massFnGtCorr (c : CorrA0) (n tNum tDen : Nat) : Bool :=
  decide (0 < n) && decide (0 < tDen) &&
  allBelow n (fun i => allBelow n (fun j =>
    corrCellOk c (corrCell c.r n i) (corrCell c.r n j) tNum tDen))

/-! ## Luminous companion on the joint ellipsoid

`massGtLum` needs the photocentre mass function f₀ = (a₀/ϖ)³/P² to exceed two rational numbers,
  (dark-like branch)  t³ / (1000·(ml+t)²)       = T·(T/(M₁lo+T))²
  (luminous branch)   (mh+t)·b³ / 1000⁴         = (M₁hi+T)·βmax³
(t, ml, mh, b in thousandths, as in `massGtLum`). Each is a lower bound on f₀, which is exactly
what `massFnGtCorr` certifies on the ellipsoid, so the correlation-aware luminous certificate is
two runs of `massFnGtCorr`. No new arithmetic is trusted.
Soundness over ℝ: `GaiaPhysics.lum_corr_certificate_sound`. -/

def massGtLumCorr (c : CorrA0) (n t ml mh b : Nat) : Bool :=
  decide (0 < t) && decide (ml ≤ mh) &&
  massFnGtCorr c n (t ^ 3) (1000 * (ml + t) ^ 2) &&
  massFnGtCorr c n ((mh + t) * b ^ 3) (1000 ^ 4)

/-! Sanity checks the kernel runs on every build. -/

example : corrEdge 4096 8 0 = -4096 := by decide
example : corrEdge 4096 8 8 = 4096 := by decide
example : zCap 4096 0 = 4096 := by decide +kernel
-- the bound on |z₃| really covers the cap: 4096² ≤ s² + 1000
example : 4096 ^ 2 ≤ zCap 4096 1000 ^ 2 + 1000 := by decide +kernel

-- a₀ = 3 mas ± 0.1, P = 1 yr ± 0.01 yr, ϖ = 0.5 mas ± 0.01, corr(a₀, P) = +0.9, k = 3 (f = 216 at the centre).
-- On an 8 × 8 grid the certified bound is f > 144.98; the box alone gives only f > 124.6.
def corrExample : CorrA0 :=
  { a0C := 3000000000000, perC := 365250000000000000, plxC := 500000000000, l11 := 73242192, l21 := 2407653688211, l22 := 1166080515722, l31 := 0, l32 := 0, l33 := 7324220, r := 4096, a0Lo := 2700, plxHi := 530, periodHi := 376207500 }

example : massFnGtCorr corrExample 8 100 1 = true := by decide +kernel
example : massFnGtCorr corrExample 8 130 1 = true := by decide +kernel
example : massFnGtCorr corrExample 8 150 1 = false := by decide +kernel
-- the same box without correlations does not reach 130
example : massFnGtA0 ⟨2700, 530, 376207500⟩ 130 1 = false := by decide

-- luminous on the ellipsoid: T = 3, M₁ ∈ [20, 40], βmax = 0.3 (branches 0.05 and 1.16, far below 144.98)
example : massGtLumCorr corrExample 8 3000 20000 40000 300 = true := by decide +kernel
-- with M₁lo = 0 and a dark companion the dark-like branch is f₀ > T: 130 passes on the ellipsoid ...
example : massGtLumCorr corrExample 8 130000 0 0 0 = true := by decide +kernel
-- ... but not on the box alone
example : massGtLum ⟨2700, 530, 376207500⟩ 130000 0 0 0 = false := by decide
-- luminous branch (40+200)·1 = 240 is above anything the ellipsoid allows
example : massGtLumCorr corrExample 8 200000 20000 40000 1000 = false := by decide +kernel

end GaiaCore
