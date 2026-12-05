import Mathlib

/-!
# GaiaPhysics.MassFunction

The physics behind `GaiaCore.massFnGt`, over the real numbers.

## Axioms (modelling assumptions, stated as hypotheses, never as `axiom`)
* Kepler's third law in solar units: a³ / P² = M₁ + M₂   (a in AU, P in years)
* The luminous star (mass M₁) traces the photocentre; the companion is dark,
  so a₁ = a · M₂ / (M₁ + M₂) and a₁ = a₀ / ϖ.

Status of each result is tracked by `#print axioms`: anything depending on
`sorryAx` is a stated goal, not a proof.
-/

namespace GaiaPhysics

/-- Astrometric mass function f = M₂³ / (M₁ + M₂)². -/
noncomputable def massFn (M₁ M₂ : ℝ) : ℝ := M₂ ^ 3 / (M₁ + M₂) ^ 2

/-- The mass function never exceeds the companion mass: f ≤ M₂.
    So a certified lower bound on f is a certified lower bound on M₂. -/
theorem companion_ge_massFn (M₁ M₂ : ℝ) (h₁ : 0 ≤ M₁) (h₂ : 0 < M₂) :
    massFn M₁ M₂ ≤ M₂ := by
  unfold massFn
  have hpos : 0 < (M₁ + M₂) ^ 2 := by positivity
  rw [div_le_iff₀ hpos]
  nlinarith [mul_nonneg (sq_nonneg M₁) h₂.le, mul_nonneg (mul_nonneg h₁ h₂.le) h₂.le]

/-- Kepler + dark companion ⇒ a₁³ / P² equals the mass function. -/
theorem massFn_of_kepler (M₁ M₂ a P : ℝ) (h₁ : 0 ≤ M₁) (h₂ : 0 < M₂) (hP : 0 < P)
    (kepler : a ^ 3 / P ^ 2 = M₁ + M₂) :
    (a * M₂ / (M₁ + M₂)) ^ 3 / P ^ 2 = massFn M₁ M₂ := by
  unfold massFn
  have hM : 0 < M₁ + M₂ := by linarith
  have ha : a ^ 3 = (M₁ + M₂) * P ^ 2 := by
    field_simp at kepler; linarith
  field_simp
  exact ha

/-- Photocentre semi-major axis from Thiele–Innes: a₀² = u + √(u² − v²) ≥ u. -/
theorem a0sq_ge_u (u v : ℝ) : u ≤ u + Real.sqrt (u ^ 2 - v ^ 2) :=
  le_add_of_nonneg_right (Real.sqrt_nonneg _)

-- Soundness of the integer certificates is proved in `GaiaPhysics.Soundness`.

#print axioms companion_ge_massFn

end GaiaPhysics
