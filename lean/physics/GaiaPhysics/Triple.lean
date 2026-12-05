import Mathlib
import GaiaCore
import GaiaPhysics.Soundness

/-!
# GaiaPhysics.Triple

Can the unseen companion be ordinary stars: one main-sequence star, or a close pair of them
(a hierarchical triple)? This file proves that it cannot when the photocentre "mass function"
f₀ = (a₀/ϖ)³ / P² exceeds the mass of the visible star.

Setup (solar units: AU, yr, M☉; light in any one passband, same unit for all stars):
* the visible star has mass M₁ and light L₁;
* the companion consists of two stars with masses mₐ, m_b ≥ 0 and light lₐ, l_b ≥ 0
  (a single star is the case m_b = l_b = 0); M₂ = mₐ + m_b, S = lₐ + l_b;
* Kepler: a³ = (M₁ + M₂)·P², with a the relative semi-major axis of the outer orbit;
* the photocentre orbit has size a₀ = a·|M₂/(M₁+M₂) − S/(L₁+S)|.

Assumption A (the only stellar-physics input): a companion star at least as massive as the visible
star is at least as bright per unit mass, m ≥ M₁ → l/m ≥ L₁/M₁, written `L₁ * m ≤ l * M₁`.
It holds for main-sequence stars next to a main-sequence primary, where light grows faster than
mass. It can fail when the visible star is evolved (giant, hot subdwarf): then L₁/M₁ is not a
main-sequence value. Stars lighter than the visible star may have any light ≥ 0.

Result: under A, f₀ ≤ M₁. So a certificate `massFnGtA0 o tNum tDen = true` with
M₁ ≤ tNum/tDen (the existing dark-companion checker, run with the primary-mass upper limit as its
threshold) is incompatible with every one- or two-star companion: `two_star_excluded`.

Not covered: companions of three or more stars, compact objects (a white-dwarf or neutron-star
pair is not excluded), and non-main-sequence luminous companions that violate A.
-/

namespace GaiaPhysics
open GaiaCore

/-- (M₁+M₂)·x³ ≤ M₁ when 0 ≤ x ≤ M₁/(M₁+M₂): the photocentre is no wider than the companion's
own orbit about the centre of mass. -/
theorem cube_le_of_le_primary_fraction {M₁ M₂ x : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hx0 : 0 ≤ x) (hx : x ≤ M₁ / (M₁ + M₂)) : (M₁ + M₂) * x ^ 3 ≤ M₁ := by
  have hM : 0 < M₁ + M₂ := by linarith
  have hc0 : 0 ≤ M₁ / (M₁ + M₂) := div_nonneg hM₁.le hM.le
  have hc1 : M₁ / (M₁ + M₂) ≤ 1 := by
    rw [div_le_one hM]
    linarith
  have h3 : x ^ 3 ≤ (M₁ / (M₁ + M₂)) ^ 3 := pow_le_pow_left₀ hx0 hx 3
  have h4 : (M₁ + M₂) * x ^ 3 ≤ (M₁ + M₂) * (M₁ / (M₁ + M₂)) ^ 3 :=
    mul_le_mul_of_nonneg_left h3 hM.le
  have h5 : (M₁ + M₂) * (M₁ / (M₁ + M₂)) ^ 3 = M₁ * (M₁ / (M₁ + M₂)) ^ 2 := by
    field_simp
  have h6 : (M₁ / (M₁ + M₂)) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hc0 (sub_nonneg.mpr hc1)]
  have h7 : M₁ * (M₁ / (M₁ + M₂)) ^ 2 ≤ M₁ * 1 := mul_le_mul_of_nonneg_left h6 hM₁.le
  linarith

/-- (M₁+M₂)·x³ ≤ M₁ when the companion is at most twice the visible star's mass and
0 ≤ x ≤ M₂/(M₁+M₂): even a completely dark companion of that mass gives f₀ ≤ (8/9)·M₁. -/
theorem cube_le_of_light_companion {M₁ M₂ x : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (h2 : M₂ ≤ 2 * M₁) (hx0 : 0 ≤ x) (hx : x ≤ M₂ / (M₁ + M₂)) : (M₁ + M₂) * x ^ 3 ≤ M₁ := by
  have hM : 0 < M₁ + M₂ := by linarith
  have hB0 : 0 ≤ M₂ / (M₁ + M₂) := div_nonneg hM₂.le hM.le
  have hB23 : M₂ / (M₁ + M₂) ≤ 2 / 3 := by
    rw [div_le_div_iff₀ hM (by norm_num)]
    linarith
  have h3 : x ^ 3 ≤ (M₂ / (M₁ + M₂)) ^ 3 := pow_le_pow_left₀ hx0 hx 3
  have h4 : (M₁ + M₂) * x ^ 3 ≤ (M₁ + M₂) * (M₂ / (M₁ + M₂)) ^ 3 :=
    mul_le_mul_of_nonneg_left h3 hM.le
  have h5 : (M₁ + M₂) * (M₂ / (M₁ + M₂)) ^ 3 = M₂ * (M₂ / (M₁ + M₂)) ^ 2 := by
    field_simp
  have hB2 : (M₂ / (M₁ + M₂)) ^ 2 ≤ ((2 : ℝ) / 3) ^ 2 := pow_le_pow_left₀ hB0 hB23 2
  have h6 : M₂ * (M₂ / (M₁ + M₂)) ^ 2 ≤ 2 * M₁ * ((2 : ℝ) / 3) ^ 2 :=
    mul_le_mul h2 hB2 (sq_nonneg _) (by linarith)
  have h7 : 2 * M₁ * ((2 : ℝ) / 3) ^ 2 = 8 / 9 * M₁ := by ring
  linarith

/-- If the companion's light satisfies L₁·M₂ ≤ 2·M₁·S, its light fraction S/(L₁+S) is at least
M₂/(2M₁+M₂). -/
theorem light_fraction_ge {M₁ M₂ L₁ S : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hL₁ : 0 < L₁)
    (hS : 0 ≤ S) (h : L₁ * M₂ ≤ 2 * M₁ * S) : M₂ / (2 * M₁ + M₂) ≤ S / (L₁ + S) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [h]

/-- Photocentre bound for a companion of total mass M₂ and total light S, given only that a
companion at least twice as massive as the visible star emits enough light (`hlight`). -/
theorem photocentre_le_primary
    (M₁ M₂ L₁ S a P a₀ : ℝ)
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hL₁ : 0 < L₁) (hS : 0 ≤ S) (hP : 0 < P)
    (hlight : 2 * M₁ ≤ M₂ → L₁ * M₂ ≤ 2 * M₁ * S)
    (kepler : a ^ 3 = (M₁ + M₂) * P ^ 2)
    (photo : a₀ = a * |M₂ / (M₁ + M₂) - S / (L₁ + S)|) :
    a₀ ^ 3 / P ^ 2 ≤ M₁ := by
  have hM : 0 < M₁ + M₂ := by linarith
  have hP2 : P ^ 2 ≠ 0 := by positivity
  have hX : ∀ x : ℝ, (a * x) ^ 3 / P ^ 2 = (M₁ + M₂) * x ^ 3 := by
    intro x
    rw [mul_pow, kepler]
    field_simp
  rw [photo, hX]
  have hq0 : 0 ≤ |M₂ / (M₁ + M₂) - S / (L₁ + S)| := abs_nonneg _
  have hB0 : 0 ≤ M₂ / (M₁ + M₂) := div_nonneg hM₂.le hM.le
  have hc0 : 0 ≤ M₁ / (M₁ + M₂) := div_nonneg hM₁.le hM.le
  have hβ0 : 0 ≤ S / (L₁ + S) := div_nonneg hS (by linarith)
  have hβ1 : S / (L₁ + S) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hsum : M₂ / (M₁ + M₂) + M₁ / (M₁ + M₂) = 1 := by
    rw [← add_div, add_comm M₂ M₁, div_self hM.ne']
  rcases le_total (M₂ / (M₁ + M₂)) (S / (L₁ + S)) with h | h
  · -- the companion holds at least as large a share of the light as of the mass
    apply cube_le_of_le_primary_fraction hM₁ hM₂ hq0
    rw [abs_le]
    constructor <;> linarith
  · rcases le_total (2 * M₁) M₂ with h2 | h2
    · -- heavy companion: Assumption A forces enough light to keep the photocentre small
      have hl := light_fraction_ge hM₁ hM₂ hL₁ hS (hlight h2)
      have hd : (M₂ - M₁) / (M₁ + M₂) ≤ M₂ / (2 * M₁ + M₂) := by
        rw [div_le_div_iff₀ hM (by linarith)]
        nlinarith [sq_nonneg M₁]
      have e : M₂ / (M₁ + M₂) - M₁ / (M₁ + M₂) = (M₂ - M₁) / (M₁ + M₂) := by
        rw [sub_div]
      apply cube_le_of_le_primary_fraction hM₁ hM₂ hq0
      rw [abs_le]
      constructor <;> linarith
    · -- companion lighter than twice the visible star: even if dark, f₀ ≤ (8/9)·M₁
      apply cube_le_of_light_companion hM₁ hM₂ h2 hq0
      rw [abs_le]
      constructor <;> linarith

/-- **Two-star bound.** A companion made of one or two stars obeying Assumption A gives a
photocentre mass function a₀³/P² of at most the visible star's mass. -/
theorem two_star_photocentre_le
    (M₁ L₁ ma mb la lb a P a₀ : ℝ)
    (hM₁ : 0 < M₁) (hL₁ : 0 < L₁)
    (hma : 0 ≤ ma) (hmb : 0 ≤ mb) (hM₂ : 0 < ma + mb)
    (hla : 0 ≤ la) (hlb : 0 ≤ lb)
    (hAa : M₁ ≤ ma → L₁ * ma ≤ la * M₁)
    (hAb : M₁ ≤ mb → L₁ * mb ≤ lb * M₁)
    (hP : 0 < P)
    (kepler : a ^ 3 = (M₁ + (ma + mb)) * P ^ 2)
    (photo : a₀ = a * |(ma + mb) / (M₁ + (ma + mb)) - (la + lb) / (L₁ + (la + lb))|) :
    a₀ ^ 3 / P ^ 2 ≤ M₁ := by
  refine photocentre_le_primary M₁ (ma + mb) L₁ (la + lb) a P a₀ hM₁ hM₂ hL₁
    (add_nonneg hla hlb) hP ?_ kepler photo
  intro h2
  rcases le_total mb ma with h | h
  · -- star a is the heavier one, so ma ≥ M₂/2 ≥ M₁
    have h1 : M₁ ≤ ma := by linarith
    have hA := hAa h1
    nlinarith [hA, mul_le_mul_of_nonneg_left h hL₁.le, mul_nonneg hM₁.le hlb]
  · have h1 : M₁ ≤ mb := by linarith
    have hA := hAb h1
    nlinarith [hA, mul_le_mul_of_nonneg_left h hL₁.le, mul_nonneg hM₁.le hla]

/-! ## Theorem 6: no one- or two-star companion (`massFnGtA0` with T ≥ M₁)

Real variables in the units of the integer certificate (a₀ and ϖ in µas, P in µd), as in
`a0_certificate_sound`. The certificate is the ordinary dark-companion one; what changes is its
threshold, which must be an upper limit on the visible star's mass (`hM₁hi`). -/

theorem two_star_excluded (o : OrbitA0) (tNum tDen : ℕ)
    (hcert : massFnGtA0 o tNum tDen = true)
    (a0 plx P M₁ L₁ ma mb la lb a : ℝ)
    (ha0 : (o.a0Lo : ℝ) ≤ a0) (hplx : 0 < plx) (hplxHi : plx ≤ o.plxHi)
    (hP : 0 < P) (hPHi : P ≤ o.periodHi)
    (hM₁ : 0 < M₁) (hM₁hi : M₁ ≤ (tNum : ℝ) / tDen) (hL₁ : 0 < L₁)
    (hma : 0 ≤ ma) (hmb : 0 ≤ mb) (hM₂ : 0 < ma + mb)
    (hla : 0 ≤ la) (hlb : 0 ≤ lb)
    (hAa : M₁ ≤ ma → L₁ * ma ≤ la * M₁)
    (hAb : M₁ ≤ mb → L₁ * mb ≤ lb * M₁)
    (kepler : a ^ 3 = (M₁ + (ma + mb)) * (P / Kyr) ^ 2)
    (photo : a0 / plx = a * |(ma + mb) / (M₁ + (ma + mb)) - (la + lb) / (L₁ + (la + lb))|) :
    False := by
  obtain ⟨-, -, htD, h⟩ := massFnGtA0_spec hcert
  have hR : (tNum : ℝ) * (o.plxHi : ℝ) ^ 3 * (o.periodHi : ℝ) ^ 2
      < (o.a0Lo : ℝ) ^ 3 * (Kyr : ℝ) ^ 2 * tDen := by
    exact_mod_cast h
  have hf := ratio_gt (by exact_mod_cast htD) (Nat.cast_nonneg _) hR ha0 hplx hplxHi hP hPHi
  have hPy : 0 < P / Kyr := div_pos hP kyr_pos
  have hle := two_star_photocentre_le M₁ L₁ ma mb la lb a (P / Kyr) (a0 / plx) hM₁ hL₁
    hma hmb hM₂ hla hlb hAa hAb hPy kepler photo
  linarith

/-! ## Reference-mass version (evolved visible stars)

Assumption A compares companion stars with the visible star's own light per unit mass, which is
not a main-sequence value when the visible star is a giant or a hot subdwarf. Here the comparison
uses a reference mass Mr instead.

Assumption R: every companion star heavier than Mr is at least as bright per unit mass as L₁/Mr,
`Mr < m → L₁ * m ≤ l * Mr`. Stars of mass at most Mr may have any light ≥ 0. Two ways to justify R
for a given star, both outside Lean:
* mass cap: no companion star is heavier than Mr at all (R holds vacuously), for example
  main-sequence stars coeval with an evolved primary whose initial mass is below Mr;
* light: the visible star is no brighter than a main-sequence star of mass Mr, and main-sequence
  light grows at least in proportion to mass above Mr.

Result: under R, f₀ ≤ max(M₁, 2·Mr). The bound 2·Mr is reached, in this model, by two companion
stars of mass just below Mr that emit no light: R says nothing about them. -/

/-- W·x³ ≤ c when 0 ≤ x ≤ c/W and 0 ≤ c ≤ W. -/
theorem cube_le_of_le_ratio {W c x : ℝ} (hW : 0 < W) (hc0 : 0 ≤ c) (hcW : c ≤ W)
    (hx0 : 0 ≤ x) (hx : x ≤ c / W) : W * x ^ 3 ≤ c := by
  have hr0 : 0 ≤ c / W := div_nonneg hc0 hW.le
  have hr1 : c / W ≤ 1 := by
    rw [div_le_one hW]
    exact hcW
  have h3 : x ^ 3 ≤ (c / W) ^ 3 := pow_le_pow_left₀ hx0 hx 3
  have h4 : W * x ^ 3 ≤ W * (c / W) ^ 3 := mul_le_mul_of_nonneg_left h3 hW.le
  have h5 : W * (c / W) ^ 3 = c * (c / W) ^ 2 := by
    field_simp
  have h6 : (c / W) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr1)]
  have h7 : c * (c / W) ^ 2 ≤ c * 1 := mul_le_mul_of_nonneg_left h6 hc0
  linarith

/-- Photocentre bound for a companion of total mass M₂ and total light S, given only that a
companion heavier than twice the reference mass emits enough light (`hlight`). -/
theorem photocentre_le_ref
    (M₁ M₂ Mr L₁ S a P a₀ : ℝ)
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hMr : 0 < Mr) (hL₁ : 0 < L₁) (hS : 0 ≤ S) (hP : 0 < P)
    (hlight : 2 * Mr < M₂ → L₁ * M₂ ≤ 2 * Mr * S)
    (kepler : a ^ 3 = (M₁ + M₂) * P ^ 2)
    (photo : a₀ = a * |M₂ / (M₁ + M₂) - S / (L₁ + S)|) :
    a₀ ^ 3 / P ^ 2 ≤ max M₁ (2 * Mr) := by
  have hM : 0 < M₁ + M₂ := by linarith
  have hP2 : P ^ 2 ≠ 0 := by positivity
  have hX : ∀ x : ℝ, (a * x) ^ 3 / P ^ 2 = (M₁ + M₂) * x ^ 3 := by
    intro x
    rw [mul_pow, kepler]
    field_simp
  rw [photo, hX]
  have hq0 : 0 ≤ |M₂ / (M₁ + M₂) - S / (L₁ + S)| := abs_nonneg _
  have hB0 : 0 ≤ M₂ / (M₁ + M₂) := div_nonneg hM₂.le hM.le
  have hc0 : 0 ≤ M₁ / (M₁ + M₂) := div_nonneg hM₁.le hM.le
  have hβ0 : 0 ≤ S / (L₁ + S) := div_nonneg hS (by linarith)
  have hβ1 : S / (L₁ + S) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hsum : M₂ / (M₁ + M₂) + M₁ / (M₁ + M₂) = 1 := by
    rw [← add_div, add_comm M₂ M₁, div_self hM.ne']
  rcases le_total (M₂ / (M₁ + M₂)) (S / (L₁ + S)) with h | h
  · -- the companion holds at least as large a share of the light as of the mass: f₀ ≤ M₁
    refine le_trans ?_ (le_max_left _ _)
    apply cube_le_of_le_primary_fraction hM₁ hM₂ hq0
    rw [abs_le]
    constructor <;> linarith
  · refine le_trans ?_ (le_max_right _ _)
    by_cases h2 : 2 * Mr < M₂
    · -- heavy companion: Assumption R forces enough light, |B − β| ≤ 2·Mr/(M₁+M₂)
      have hl := light_fraction_ge hMr hM₂ hL₁ hS (hlight h2)
      have hd : (M₂ - 2 * Mr) / (M₁ + M₂) ≤ M₂ / (2 * Mr + M₂) := by
        rw [div_le_div_iff₀ hM (by linarith)]
        nlinarith [sq_nonneg Mr, mul_pos hM₁ hM₂]
      have e : M₂ / (M₁ + M₂) - 2 * Mr / (M₁ + M₂) = (M₂ - 2 * Mr) / (M₁ + M₂) := by
        rw [sub_div]
      have hy0 : 0 ≤ 2 * Mr / (M₁ + M₂) := div_nonneg (by linarith) hM.le
      apply cube_le_of_le_ratio hM (by linarith) (by linarith) hq0
      rw [abs_le]
      constructor <;> linarith
    · -- companion of at most twice the reference mass: even if dark, f₀ ≤ M₂ ≤ 2·Mr
      have h2' : M₂ ≤ 2 * Mr := not_lt.mp h2
      have h8 : (M₁ + M₂) * |M₂ / (M₁ + M₂) - S / (L₁ + S)| ^ 3 ≤ M₂ := by
        apply cube_le_of_le_ratio hM hM₂.le (by linarith) hq0
        rw [abs_le]
        constructor <;> linarith
      linarith

/-- **Two-star bound, reference-mass version.** A companion made of one or two stars obeying
Assumption R gives a photocentre mass function of at most max(M₁, 2·Mr). -/
theorem two_star_ref_photocentre_le
    (M₁ L₁ Mr ma mb la lb a P a₀ : ℝ)
    (hM₁ : 0 < M₁) (hL₁ : 0 < L₁) (hMr : 0 < Mr)
    (hma : 0 ≤ ma) (hmb : 0 ≤ mb) (hM₂ : 0 < ma + mb)
    (hla : 0 ≤ la) (hlb : 0 ≤ lb)
    (hRa : Mr < ma → L₁ * ma ≤ la * Mr)
    (hRb : Mr < mb → L₁ * mb ≤ lb * Mr)
    (hP : 0 < P)
    (kepler : a ^ 3 = (M₁ + (ma + mb)) * P ^ 2)
    (photo : a₀ = a * |(ma + mb) / (M₁ + (ma + mb)) - (la + lb) / (L₁ + (la + lb))|) :
    a₀ ^ 3 / P ^ 2 ≤ max M₁ (2 * Mr) := by
  refine photocentre_le_ref M₁ (ma + mb) Mr L₁ (la + lb) a P a₀ hM₁ hM₂ hMr hL₁
    (add_nonneg hla hlb) hP ?_ kepler photo
  intro h2
  rcases le_total mb ma with h | h
  · -- star a is the heavier one, so ma ≥ M₂/2 > Mr
    have h1 : Mr < ma := by linarith
    have hA := hRa h1
    nlinarith [hA, mul_le_mul_of_nonneg_left h hL₁.le, mul_nonneg hMr.le hlb]
  · have h1 : Mr < mb := by linarith
    have hA := hRb h1
    nlinarith [hA, mul_le_mul_of_nonneg_left h hL₁.le, mul_nonneg hMr.le hla]

/-- **Theorem 7.** A `massFnGtA0` certificate whose threshold is at least the visible star's mass
and at least twice the reference mass is incompatible with every one- or two-star companion
obeying Assumption R. Units as in `two_star_excluded`. -/
theorem two_star_excluded_ref (o : OrbitA0) (tNum tDen : ℕ)
    (hcert : massFnGtA0 o tNum tDen = true)
    (a0 plx P M₁ L₁ Mr ma mb la lb a : ℝ)
    (ha0 : (o.a0Lo : ℝ) ≤ a0) (hplx : 0 < plx) (hplxHi : plx ≤ o.plxHi)
    (hP : 0 < P) (hPHi : P ≤ o.periodHi)
    (hM₁ : 0 < M₁) (hM₁hi : M₁ ≤ (tNum : ℝ) / tDen) (hL₁ : 0 < L₁)
    (hMr : 0 < Mr) (hMrhi : 2 * Mr ≤ (tNum : ℝ) / tDen)
    (hma : 0 ≤ ma) (hmb : 0 ≤ mb) (hM₂ : 0 < ma + mb)
    (hla : 0 ≤ la) (hlb : 0 ≤ lb)
    (hRa : Mr < ma → L₁ * ma ≤ la * Mr)
    (hRb : Mr < mb → L₁ * mb ≤ lb * Mr)
    (kepler : a ^ 3 = (M₁ + (ma + mb)) * (P / Kyr) ^ 2)
    (photo : a0 / plx = a * |(ma + mb) / (M₁ + (ma + mb)) - (la + lb) / (L₁ + (la + lb))|) :
    False := by
  obtain ⟨-, -, htD, h⟩ := massFnGtA0_spec hcert
  have hR : (tNum : ℝ) * (o.plxHi : ℝ) ^ 3 * (o.periodHi : ℝ) ^ 2
      < (o.a0Lo : ℝ) ^ 3 * (Kyr : ℝ) ^ 2 * tDen := by
    exact_mod_cast h
  have hf := ratio_gt (by exact_mod_cast htD) (Nat.cast_nonneg _) hR ha0 hplx hplxHi hP hPHi
  have hPy : 0 < P / Kyr := div_pos hP kyr_pos
  have hle := two_star_ref_photocentre_le M₁ L₁ Mr ma mb la lb a (P / Kyr) (a0 / plx) hM₁ hL₁ hMr
    hma hmb hM₂ hla hlb hRa hRb hPy kepler photo
  have hmax : max M₁ (2 * Mr) ≤ (tNum : ℝ) / tDen := max_le hM₁hi hMrhi
  linarith

#print axioms two_star_photocentre_le
#print axioms two_star_excluded
#print axioms two_star_ref_photocentre_le
#print axioms two_star_excluded_ref

end GaiaPhysics
