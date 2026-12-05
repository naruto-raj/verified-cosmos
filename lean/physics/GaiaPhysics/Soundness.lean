import Mathlib
import GaiaCore
import GaiaPhysics.MassFunction
import GaiaPhysics.Luminous

/-!
# GaiaPhysics.Soundness

The bridge. `GaiaCore` checks integer inequalities with `decide`; `GaiaPhysics` proves physics
over ℝ. This file proves that a `true` certificate from the integer checker implies the
physical statement "companion mass > T" for **every** real orbit consistent with the bounds.

Units of the real variables match the integer ones: a₀ and ϖ in µas, P in µd. The physical
quantities are a₁ = a₀/ϖ (AU) and P/Kyr (years). Modelling assumptions are hypotheses:
Kepler's third law, the photocentre model, and that the true values lie inside the bounds.
-/

namespace GaiaPhysics
open GaiaCore

lemma kyr_pos : (0 : ℝ) < (Kyr : ℝ) := by unfold Kyr; norm_num

/-! ## Unpacking the integer certificates -/

theorem massFnGtA0_spec {o : OrbitA0} {tNum tDen : ℕ} (h : massFnGtA0 o tNum tDen = true) :
    0 < o.plxHi ∧ 0 < o.periodHi ∧ 0 < tDen ∧
    tNum * o.plxHi ^ 3 * o.periodHi ^ 2 < o.a0Lo ^ 3 * Kyr ^ 2 * tDen := by
  simp only [massFnGtA0, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, h2, h3, h4⟩

theorem massGtLum_spec {o : OrbitA0} {t ml mh b : ℕ} (h : massGtLum o t ml mh b = true) :
    0 < o.plxHi ∧ 0 < o.periodHi ∧ 0 < t ∧ ml ≤ mh ∧
    t ^ 3 * o.plxHi ^ 3 * o.periodHi ^ 2 < o.a0Lo ^ 3 * Kyr ^ 2 * 1000 * (ml + t) ^ 2 ∧
    (mh + t) * b ^ 3 * o.plxHi ^ 3 * o.periodHi ^ 2 < o.a0Lo ^ 3 * Kyr ^ 2 * 1000 ^ 4 := by
  simp only [massGtLum, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem massFnGt_spec {o : Orbit} {tNum tDen : ℕ} (h : massFnGt o tNum tDen = true) :
    0 < o.plxHi ∧ 0 < o.periodHi ∧ 0 < tDen ∧
    8 * tNum ^ 2 * o.plxHi ^ 6 * o.periodHi ^ 4 < o.twoU ^ 3 * tDen ^ 2 * Kyr ^ 4 := by
  simp only [massFnGt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, h2, h3, h4⟩

/-! ## Worst-case bounds transfer to every consistent real orbit -/

/-- If d·ϖhi³·Phi² < a₀lo³·Kyr²·c then d/c < (a₀/ϖ)³/(P/Kyr)² for all a₀ ≥ a₀lo, ϖ ≤ ϖhi, P ≤ Phi. -/
theorem ratio_gt {a0Lo plxHi PHi : ℕ} {a0 plx P c d : ℝ}
    (hc : 0 < c) (hd : 0 ≤ d)
    (h : d * (plxHi : ℝ) ^ 3 * (PHi : ℝ) ^ 2 < (a0Lo : ℝ) ^ 3 * (Kyr : ℝ) ^ 2 * c)
    (ha : (a0Lo : ℝ) ≤ a0) (hplx : 0 < plx) (hplxHi : plx ≤ plxHi)
    (hP : 0 < P) (hPHi : P ≤ PHi) :
    d / c < (a0 / plx) ^ 3 / (P / Kyr) ^ 2 := by
  have hK := kyr_pos
  have hplx' := hplx.ne'
  have hP' := hP.ne'
  have hK' := hK.ne'
  have e : (a0 / plx) ^ 3 / (P / Kyr) ^ 2 = a0 ^ 3 * (Kyr : ℝ) ^ 2 / (plx ^ 3 * P ^ 2) := by
    field_simp
  rw [e, div_lt_div_iff₀ hc (by positivity)]
  have h1 : plx ^ 3 * P ^ 2 ≤ (plxHi : ℝ) ^ 3 * (PHi : ℝ) ^ 2 :=
    mul_le_mul (pow_le_pow_left₀ hplx.le hplxHi 3) (pow_le_pow_left₀ hP.le hPHi 2)
      (by positivity) (by positivity)
  have h2 : (a0Lo : ℝ) ^ 3 ≤ a0 ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) ha 3
  have h3 : d * (plx ^ 3 * P ^ 2) ≤ d * ((plxHi : ℝ) ^ 3 * (PHi : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left h1 hd
  have h4 : (a0Lo : ℝ) ^ 3 * (Kyr : ℝ) ^ 2 * c ≤ a0 ^ 3 * (Kyr : ℝ) ^ 2 * c :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) hc.le
  linarith

/-! ## Theorem 1 — dark companion, photocentre semi-major axis (`massFnGtA0`) -/

theorem a0_certificate_sound (o : OrbitA0) (tNum tDen : ℕ)
    (hcert : massFnGtA0 o tNum tDen = true)
    (a0 plx P M₁ M₂ a : ℝ)
    (ha0 : (o.a0Lo : ℝ) ≤ a0) (hplx : 0 < plx) (hplxHi : plx ≤ o.plxHi)
    (hP : 0 < P) (hPHi : P ≤ o.periodHi) (h₁ : 0 ≤ M₁) (h₂ : 0 < M₂)
    (kepler : a ^ 3 / (P / Kyr) ^ 2 = M₁ + M₂)
    (dark : a0 / plx = a * M₂ / (M₁ + M₂)) :
    (tNum : ℝ) / tDen < M₂ := by
  obtain ⟨-, -, htD, h⟩ := massFnGtA0_spec hcert
  have hR : (tNum : ℝ) * (o.plxHi : ℝ) ^ 3 * (o.periodHi : ℝ) ^ 2
      < (o.a0Lo : ℝ) ^ 3 * (Kyr : ℝ) ^ 2 * tDen := by
    exact_mod_cast h
  have hf := ratio_gt (by exact_mod_cast htD) (Nat.cast_nonneg _) hR ha0 hplx hplxHi hP hPHi
  have hPy : 0 < P / Kyr := div_pos hP kyr_pos
  rw [dark, massFn_of_kepler M₁ M₂ a (P / Kyr) h₁ h₂ hPy kepler] at hf
  exact lt_of_lt_of_le hf (companion_ge_massFn M₁ M₂ h₁ h₂)

/-! ## Theorem 2 — luminous companion (`massGtLum`) -/

theorem lum_certificate_sound (o : OrbitA0) (t ml mh b : ℕ)
    (hcert : massGtLum o t ml mh b = true)
    (a0 plx P M₁ M₂ a β : ℝ)
    (ha0 : (o.a0Lo : ℝ) ≤ a0) (hplx : 0 < plx) (hplxHi : plx ≤ o.plxHi)
    (hP : 0 < P) (hPHi : P ≤ o.periodHi)
    (hM₁lo : (ml : ℝ) / 1000 ≤ M₁) (hM₁hi : M₁ ≤ (mh : ℝ) / 1000) (hM₂ : 0 < M₂)
    (hβ0 : 0 ≤ β) (hβ : β ≤ (b : ℝ) / 1000)
    (kepler : a ^ 3 = (M₁ + M₂) * (P / Kyr) ^ 2)
    (photo : a0 / plx = a * |M₂ / (M₁ + M₂) - β|) :
    (t : ℝ) / 1000 < M₂ := by
  obtain ⟨-, -, ht, -, hD, hL⟩ := massGtLum_spec hcert
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hmlR : (0 : ℝ) ≤ ml := Nat.cast_nonneg _
  have hDR : (t : ℝ) ^ 3 * (o.plxHi : ℝ) ^ 3 * (o.periodHi : ℝ) ^ 2
      < (o.a0Lo : ℝ) ^ 3 * (Kyr : ℝ) ^ 2 * (1000 * ((ml : ℝ) + t) ^ 2) := by
    have := (Nat.cast_lt (α := ℝ)).mpr hD
    push_cast at this
    linarith
  have hLR : ((mh : ℝ) + t) * (b : ℝ) ^ 3 * (o.plxHi : ℝ) ^ 3 * (o.periodHi : ℝ) ^ 2
      < (o.a0Lo : ℝ) ^ 3 * (Kyr : ℝ) ^ 2 * (1000 : ℝ) ^ 4 := by
    have := (Nat.cast_lt (α := ℝ)).mpr hL
    push_cast at this
    linarith
  have hsum : (0 : ℝ) < ml + t := by linarith
  have fD := ratio_gt (mul_pos (by norm_num) (pow_pos hsum 2)) (by positivity) hDR
    ha0 hplx hplxHi hP hPHi
  have fL := ratio_gt (by norm_num) (by positivity) hLR ha0 hplx hplxHi hP hPHi
  have hPy : 0 < P / Kyr := div_pos hP kyr_pos
  apply companion_gt_luminous M₁ M₂ ((t : ℝ) / 1000) β ((b : ℝ) / 1000) ((ml : ℝ) / 1000)
    ((mh : ℝ) / 1000) a (P / Kyr) (a0 / plx) (by positivity) hM₁lo hM₁hi hM₂ (by positivity)
    hβ0 hβ hPy kepler photo
  · have hne : (ml : ℝ) + t ≠ 0 := hsum.ne'
    have e : (t : ℝ) / 1000 * ((t : ℝ) / 1000 / ((ml : ℝ) / 1000 + (t : ℝ) / 1000)) ^ 2
        = (t : ℝ) ^ 3 / (1000 * ((ml : ℝ) + t) ^ 2) := by
      field_simp
    rw [e]
    exact fD
  · have e : ((mh : ℝ) / 1000 + (t : ℝ) / 1000) * ((b : ℝ) / 1000) ^ 3
        = ((mh : ℝ) + t) * (b : ℝ) ^ 3 / (1000 : ℝ) ^ 4 := by
      field_simp
    rw [e]
    exact fL

/-! ## Theorem 3 — dark companion, Thiele–Innes elements (`massFnGt`) -/

/-- The integer `sqMin` never exceeds x² for any real x inside the interval. -/
theorem Iv.sqMin_le (v : Iv) (x : ℝ) (hlo : (v.lo : ℝ) ≤ x) (hhi : x ≤ (v.hi : ℝ)) :
    ((v.sqMin : ℕ) : ℝ) ≤ x ^ 2 := by
  unfold Iv.sqMin
  split_ifs with h
  · simp only [Nat.cast_zero]; positivity
  · have hc : ∀ n : ℤ, ((n.natAbs ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by
      intro n; push_cast [Nat.cast_natAbs, Int.cast_abs, sq_abs]; rfl
    rcases not_and_or.mp h with h' | h'
    · -- lo > 0
      have hl : (0 : ℝ) < v.lo := by exact_mod_cast (lt_of_not_ge h')
      calc ((min (v.lo.natAbs ^ 2) (v.hi.natAbs ^ 2) : ℕ) : ℝ)
          ≤ ((v.lo.natAbs ^ 2 : ℕ) : ℝ) := by exact_mod_cast min_le_left _ _
        _ = (v.lo : ℝ) ^ 2 := hc _
        _ ≤ x ^ 2 := pow_le_pow_left₀ hl.le hlo 2
    · -- hi < 0
      have hh : (v.hi : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge h')
      calc ((min (v.lo.natAbs ^ 2) (v.hi.natAbs ^ 2) : ℕ) : ℝ)
          ≤ ((v.hi.natAbs ^ 2 : ℕ) : ℝ) := by exact_mod_cast min_le_right _ _
        _ = (v.hi : ℝ) ^ 2 := hc _
        _ ≤ x ^ 2 := by nlinarith

theorem ti_certificate_sound (o : Orbit) (tNum tDen : ℕ)
    (hcert : massFnGt o tNum tDen = true)
    (A B F G a0 plx P M₁ M₂ a : ℝ)
    (hA : (o.A.lo : ℝ) ≤ A ∧ A ≤ o.A.hi) (hB : (o.B.lo : ℝ) ≤ B ∧ B ≤ o.B.hi)
    (hF : (o.F.lo : ℝ) ≤ F ∧ F ≤ o.F.hi) (hG : (o.G.lo : ℝ) ≤ G ∧ G ≤ o.G.hi)
    (hu : (A ^ 2 + B ^ 2 + F ^ 2 + G ^ 2) / 2 ≤ a0 ^ 2) (ha0 : 0 ≤ a0)
    (hplx : 0 < plx) (hplxHi : plx ≤ o.plxHi) (hP : 0 < P) (hPHi : P ≤ o.periodHi)
    (h₁ : 0 ≤ M₁) (h₂ : 0 < M₂)
    (kepler : a ^ 3 / (P / Kyr) ^ 2 = M₁ + M₂)
    (dark : a0 / plx = a * M₂ / (M₁ + M₂)) :
    (tNum : ℝ) / tDen < M₂ := by
  obtain ⟨-, -, htD, h⟩ := massFnGt_spec hcert
  have hK := kyr_pos
  have hplx' := hplx.ne'
  have hP' := hP.ne'
  have hK' := hK.ne'
  have hD : (0 : ℝ) < tDen := by exact_mod_cast htD
  have hR : 8 * (tNum : ℝ) ^ 2 * (o.plxHi : ℝ) ^ 6 * (o.periodHi : ℝ) ^ 4
      < (o.twoU : ℝ) ^ 3 * (tDen : ℝ) ^ 2 * (Kyr : ℝ) ^ 4 := by
    exact_mod_cast h
  have hS : (o.twoU : ℝ) ≤ 2 * a0 ^ 2 := by
    have e : (o.twoU : ℝ) = (o.A.sqMin : ℝ) + o.B.sqMin + o.F.sqMin + o.G.sqMin := by
      unfold Orbit.twoU; push_cast; ring
    rw [e]
    linarith [Iv.sqMin_le o.A A hA.1 hA.2, Iv.sqMin_le o.B B hB.1 hB.2,
      Iv.sqMin_le o.F F hF.1 hF.2, Iv.sqMin_le o.G G hG.1 hG.2]
  have hcube : (o.twoU : ℝ) ^ 3 ≤ 8 * a0 ^ 6 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) hS 3
    nlinarith [this]
  have h1 : plx ^ 6 * P ^ 4 ≤ (o.plxHi : ℝ) ^ 6 * (o.periodHi : ℝ) ^ 4 :=
    mul_le_mul (pow_le_pow_left₀ hplx.le hplxHi 6) (pow_le_pow_left₀ hP.le hPHi 4)
      (by positivity) (by positivity)
  have key : (tNum : ℝ) ^ 2 * (plx ^ 6 * P ^ 4) < a0 ^ 6 * (Kyr : ℝ) ^ 4 * (tDen : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * (tNum : ℝ) ^ 2)
    have := mul_le_mul_of_nonneg_right hcube (by positivity : (0 : ℝ) ≤ (tDen : ℝ) ^ 2 * (Kyr : ℝ) ^ 4)
    nlinarith
  set f := (a0 / plx) ^ 3 / (P / Kyr) ^ 2 with hf
  have hf0 : 0 ≤ f := by positivity
  have hsq : ((tNum : ℝ) / tDen) ^ 2 < f ^ 2 := by
    have e : f ^ 2 = a0 ^ 6 * (Kyr : ℝ) ^ 4 / (plx ^ 6 * P ^ 4) := by
      rw [hf]; field_simp
    rw [e, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hlt : (tNum : ℝ) / tDen < f := lt_of_pow_lt_pow_left₀ 2 hf0 hsq
  have hPy : 0 < P / Kyr := div_pos hP hK
  rw [hf, dark, massFn_of_kepler M₁ M₂ a (P / Kyr) h₁ h₂ hPy kepler] at hlt
  exact lt_of_lt_of_le hlt (companion_ge_massFn M₁ M₂ h₁ h₂)

/-! ## Theorem 5 — spectroscopic orbit of the primary (`massFnSpecGt`)

Real variables are in the units of the integer certificate: K in m/s, P in µd, e dimensionless.
`q` stands for √(1 − e²) and `s` for sin i. `c` is 2π·GM☉ in these units; it is only assumed to
be at most `specC`. The modelling hypothesis `spec` is the single-lined spectroscopic relation
K³·P·(1 − e²)^(3/2) = c·(M₂·sin i)³/(M₁ + M₂)² for the primary's own velocity curve.
No parallax and no dark-companion assumption appear. -/

theorem massFnSpecGt_spec {o : OrbitSB1} {tNum tDen : ℕ} (h : massFnSpecGt o tNum tDen = true) :
    0 < o.kLo ∧ 0 < o.periodLo ∧ 0 < tDen ∧ o.eccHi < 1000000 ∧
    tNum ^ 2 * specC ^ 2 * 10 ^ 36
      < o.kLo ^ 6 * o.periodLo ^ 2 * (10 ^ 12 - o.eccHi ^ 2) ^ 3 * tDen ^ 2 := by
  simp only [massFnSpecGt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

theorem spec_certificate_sound (o : OrbitSB1) (tNum tDen : ℕ)
    (hcert : massFnSpecGt o tNum tDen = true)
    (K P e q s c M₁ M₂ : ℝ)
    (hK : (o.kLo : ℝ) ≤ K) (hP : (o.periodLo : ℝ) ≤ P)
    (he0 : 0 ≤ e) (heHi : e ≤ (o.eccHi : ℝ) / 1000000)
    (hq0 : 0 ≤ q) (hq : q ^ 2 = 1 - e ^ 2)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hc0 : 0 < c) (hc : c ≤ (specC : ℝ))
    (h₁ : 0 ≤ M₁) (h₂ : 0 < M₂)
    (spec : K ^ 3 * P * q ^ 3 = c * ((M₂ * s) ^ 3 / (M₁ + M₂) ^ 2)) :
    (tNum : ℝ) / tDen < M₂ := by
  obtain ⟨-, -, htD, hecc, h⟩ := massFnSpecGt_spec hcert
  have htDR : (0 : ℝ) < (tDen : ℝ) := by exact_mod_cast htD
  have hC0 : (0 : ℝ) < (specC : ℝ) := by unfold specC; push_cast; norm_num
  have hK0 : (0 : ℝ) ≤ K := le_trans (Nat.cast_nonneg _) hK
  have hP0 : (0 : ℝ) ≤ P := le_trans (Nat.cast_nonneg _) hP
  -- eccentricity: with E = eccHi / 1e6 < 1,  0 ≤ 1 − E² ≤ 1 − e²
  have hE0 : (0 : ℝ) ≤ (o.eccHi : ℝ) / 1000000 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  have hE1 : (o.eccHi : ℝ) / 1000000 < 1 := by
    rw [div_lt_one (by norm_num)]
    exact_mod_cast hecc
  have hEsq : ((o.eccHi : ℝ) / 1000000) ^ 2 < 1 := by
    nlinarith [mul_nonneg hE0 (sub_nonneg.mpr hE1.le)]
  have hesq : e ^ 2 ≤ ((o.eccHi : ℝ) / 1000000) ^ 2 := pow_le_pow_left₀ he0 heHi 2
  have hw0 : (0 : ℝ) ≤ 1 - ((o.eccHi : ℝ) / 1000000) ^ 2 := by linarith
  have hw : 1 - ((o.eccHi : ℝ) / 1000000) ^ 2 ≤ 1 - e ^ 2 := by linarith
  -- the natural-number subtraction 1e12 − eccHi² does not truncate
  have hle : o.eccHi ^ 2 ≤ 10 ^ 12 := by
    calc o.eccHi ^ 2 ≤ 1000000 ^ 2 := Nat.pow_le_pow_left hecc.le 2
      _ = 10 ^ 12 := by norm_num
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = 10 ^ 12 - o.eccHi ^ 2 := ⟨_, rfl⟩
  rw [← hd] at h
  have hdR : (d : ℝ) = 10 ^ 12 * (1 - ((o.eccHi : ℝ) / 1000000) ^ 2) := by
    rw [hd, Nat.cast_sub hle]
    push_cast
    ring
  -- the integer inequality, over ℝ
  have hR : (tNum : ℝ) ^ 2 * (specC : ℝ) ^ 2 * 10 ^ 36
      < (o.kLo : ℝ) ^ 6 * (o.periodLo : ℝ) ^ 2 * (d : ℝ) ^ 3 * (tDen : ℝ) ^ 2 := by
    exact_mod_cast h
  rw [hdR] at hR
  -- X = K³·P·q³ is at least its worst-case value
  have hX0 : 0 ≤ K ^ 3 * P * q ^ 3 :=
    mul_nonneg (mul_nonneg (pow_nonneg hK0 3) hP0) (pow_nonneg hq0 3)
  have hXsq : (K ^ 3 * P * q ^ 3) ^ 2 = K ^ 6 * P ^ 2 * (1 - e ^ 2) ^ 3 := by
    rw [← hq]
    ring
  have a1 : (o.kLo : ℝ) ^ 6 ≤ K ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hK 6
  have a2 : (o.periodLo : ℝ) ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hP 2
  have a3 : (1 - ((o.eccHi : ℝ) / 1000000) ^ 2) ^ 3 ≤ (1 - e ^ 2) ^ 3 :=
    pow_le_pow_left₀ hw0 hw 3
  have b1 : (o.kLo : ℝ) ^ 6 * (o.periodLo : ℝ) ^ 2 ≤ K ^ 6 * P ^ 2 :=
    mul_le_mul a1 a2 (by positivity) (by positivity)
  have b2 : (o.kLo : ℝ) ^ 6 * (o.periodLo : ℝ) ^ 2 * (1 - ((o.eccHi : ℝ) / 1000000) ^ 2) ^ 3
      ≤ K ^ 6 * P ^ 2 * (1 - e ^ 2) ^ 3 :=
    mul_le_mul b1 a3 (pow_nonneg hw0 3) (by positivity)
  rw [← hXsq] at b2
  have hsq : ((tNum : ℝ) * (specC : ℝ)) ^ 2 < (K ^ 3 * P * q ^ 3 * (tDen : ℝ)) ^ 2 := by
    have h3 : (10 : ℝ) ^ 36 * ((tNum : ℝ) * (specC : ℝ)) ^ 2
        < (10 : ℝ) ^ 36 * (K ^ 3 * P * q ^ 3 * (tDen : ℝ)) ^ 2 := by
      calc (10 : ℝ) ^ 36 * ((tNum : ℝ) * (specC : ℝ)) ^ 2
          = (tNum : ℝ) ^ 2 * (specC : ℝ) ^ 2 * 10 ^ 36 := by ring
        _ < (o.kLo : ℝ) ^ 6 * (o.periodLo : ℝ) ^ 2
              * (10 ^ 12 * (1 - ((o.eccHi : ℝ) / 1000000) ^ 2)) ^ 3 * (tDen : ℝ) ^ 2 := hR
        _ = (10 : ℝ) ^ 36 * ((o.kLo : ℝ) ^ 6 * (o.periodLo : ℝ) ^ 2
              * (1 - ((o.eccHi : ℝ) / 1000000) ^ 2) ^ 3 * (tDen : ℝ) ^ 2) := by ring
        _ ≤ (10 : ℝ) ^ 36 * ((K ^ 3 * P * q ^ 3) ^ 2 * (tDen : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right b2 (sq_nonneg _)) (by positivity)
        _ = (10 : ℝ) ^ 36 * (K ^ 3 * P * q ^ 3 * (tDen : ℝ)) ^ 2 := by ring
    exact lt_of_mul_lt_mul_left h3 (by positivity)
  have hlt : (tNum : ℝ) * (specC : ℝ) < K ^ 3 * P * q ^ 3 * (tDen : ℝ) :=
    lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hX0 htDR.le) hsq
  -- (M₂·sin i)³/(M₁+M₂)² ≤ M₂³/(M₁+M₂)² ≤ M₂
  have hs3 : (M₂ * s) ^ 3 ≤ M₂ ^ 3 :=
    pow_le_pow_left₀ (mul_nonneg h₂.le hs0) (mul_le_of_le_one_right h₂.le hs1) 3
  have hg : (M₂ * s) ^ 3 / (M₁ + M₂) ^ 2 ≤ M₂ := by
    have h4 : (M₂ * s) ^ 3 / (M₁ + M₂) ^ 2 ≤ M₂ ^ 3 / (M₁ + M₂) ^ 2 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hs3 (inv_nonneg.mpr (sq_nonneg _))
    have h5 := companion_ge_massFn M₁ M₂ h₁ h₂
    unfold massFn at h5
    linarith
  have hXle : K ^ 3 * P * q ^ 3 ≤ (specC : ℝ) * M₂ := by
    rw [spec]
    calc c * ((M₂ * s) ^ 3 / (M₁ + M₂) ^ 2) ≤ c * M₂ := mul_le_mul_of_nonneg_left hg hc0.le
      _ ≤ (specC : ℝ) * M₂ := mul_le_mul_of_nonneg_right hc h₂.le
  have h6 : (tNum : ℝ) * (specC : ℝ) < (specC : ℝ) * M₂ * (tDen : ℝ) :=
    lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right hXle htDR.le)
  have h7 : (specC : ℝ) * (tNum : ℝ) < (specC : ℝ) * (M₂ * (tDen : ℝ)) := by
    calc (specC : ℝ) * (tNum : ℝ) = (tNum : ℝ) * (specC : ℝ) := by ring
      _ < (specC : ℝ) * M₂ * (tDen : ℝ) := h6
      _ = (specC : ℝ) * (M₂ * (tDen : ℝ)) := by ring
  rw [div_lt_iff₀ htDR]
  exact lt_of_mul_lt_mul_left h7 hC0.le

#print axioms a0_certificate_sound
#print axioms lum_certificate_sound
#print axioms ti_certificate_sound
#print axioms spec_certificate_sound

end GaiaPhysics
