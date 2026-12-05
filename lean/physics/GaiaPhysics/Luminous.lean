import Mathlib

/-!
# GaiaPhysics.Luminous

Companion mass bound from the photocentre orbit **without** assuming the companion is dark.

Setup (solar units: AU, yr, M☉):
* Kepler: a³ = (M₁ + M₂)·P², with a the relative semi-major axis
* mass fraction B = M₂/(M₁+M₂), light fraction 0 ≤ β ≤ βmax
* the photocentre orbit has size a₀ = a·|B − β|
* the primary's mass is only known to lie in [M₁lo, M₁hi]

If a₀³/P² exceeds both T·(T/(M₁lo+T))² and (M₁hi+T)·βmax³, then M₂ > T.
These two inequalities are exactly what `GaiaCore.massGtLum` checks on integers.
-/

namespace GaiaPhysics

/-- The photocentre factor is at most max(B, βmax). -/
theorem photocentre_factor_le {B β βmax : ℝ} (hB : 0 ≤ B) (hβ0 : 0 ≤ β) (hβ : β ≤ βmax) :
    |B - β| ≤ max B βmax := by
  rcases le_total β B with h | h
  · rw [abs_of_nonneg (by linarith)]
    exact le_trans (by linarith) (le_max_left _ _)
  · rw [abs_of_nonpos (by linarith)]
    exact le_trans (by linarith) (le_max_right _ _)

theorem companion_gt_luminous
    (M₁ M₂ T β βmax M₁lo M₁hi a P a₀ : ℝ)
    (hM₁lo : 0 ≤ M₁lo) (hlo : M₁lo ≤ M₁) (hhi : M₁ ≤ M₁hi) (hM₂ : 0 < M₂) (hT : 0 < T)
    (hβ0 : 0 ≤ β) (hβ : β ≤ βmax) (hP : 0 < P)
    (kepler : a ^ 3 = (M₁ + M₂) * P ^ 2)
    (photo : a₀ = a * |M₂ / (M₁ + M₂) - β|)
    (cert_dark : a₀ ^ 3 / P ^ 2 > T * (T / (M₁lo + T)) ^ 2)
    (cert_lum : a₀ ^ 3 / P ^ 2 > (M₁hi + T) * βmax ^ 3) :
    T < M₂ := by
  by_contra hlt
  have hle : M₂ ≤ T := not_lt.mp hlt
  have hM : 0 < M₁ + M₂ := by linarith
  have hP2 : P ^ 2 ≠ 0 := by positivity
  have hB0 : 0 ≤ M₂ / (M₁ + M₂) := div_nonneg hM₂.le hM.le
  have hq0 : 0 ≤ |M₂ / (M₁ + M₂) - β| := abs_nonneg _
  have hX : a₀ ^ 3 / P ^ 2 = (M₁ + M₂) * |M₂ / (M₁ + M₂) - β| ^ 3 := by
    rw [photo, mul_pow, kepler]
    field_simp
  rcases le_max_iff.mp (photocentre_factor_le hB0 hβ0 hβ) with h | h
  · -- photocentre no wider than the primary's own orbit
    have hB_le : M₂ / (M₁ + M₂) ≤ T / (M₁lo + T) := by
      rw [div_le_div_iff₀ hM (by linarith)]
      nlinarith [mul_le_mul hle hlo hM₁lo hT.le]
    have h1 : (M₁ + M₂) * |M₂ / (M₁ + M₂) - β| ^ 3 ≤ (M₁ + M₂) * (M₂ / (M₁ + M₂)) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 h 3) hM.le
    have h2 : (M₁ + M₂) * (M₂ / (M₁ + M₂)) ^ 3 = M₂ * (M₂ / (M₁ + M₂)) ^ 2 := by
      field_simp
    have h3 : M₂ * (M₂ / (M₁ + M₂)) ^ 2 ≤ T * (T / (M₁lo + T)) ^ 2 :=
      mul_le_mul hle (pow_le_pow_left₀ hB0 hB_le 2) (sq_nonneg _) hT.le
    linarith
  · -- photocentre dominated by the companion's light: bounded by βmax
    have h1 : (M₁ + M₂) * |M₂ / (M₁ + M₂) - β| ^ 3 ≤ (M₁hi + T) * βmax ^ 3 :=
      mul_le_mul (by linarith) (pow_le_pow_left₀ hq0 h 3) (pow_nonneg hq0 3) (by linarith)
    linarith

#print axioms companion_gt_luminous

end GaiaPhysics
