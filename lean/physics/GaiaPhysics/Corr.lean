import Mathlib
import GaiaCore
import GaiaPhysics.MassFunction
import GaiaPhysics.Soundness

/-!
# GaiaPhysics.Corr

Soundness of the correlation-aware certificate `GaiaCore.massFnGtCorr`.

If the certificate is `true`, then for EVERY real (a₀, ϖ, P) that can be written as a point of
the integer ellipsoid

    D·a₀ ≥ a0C + l11·z₁,   D·P ≤ perC + l21·z₁ + l22·z₂,   D·ϖ ≤ plxC + l31·z₁ + l32·z₂ + l33·z₃,
    z₁² + z₂² + z₃² ≤ r²,

and that also lies in the k-sigma box (a₀ ≥ a0Lo, ϖ ≤ plxHi, P ≤ periodHi), the companion
mass exceeds tNum/tDen. The grid covering of the ball is part of the proof, so the only
things left outside Lean are the ones listed as hypotheses: that the true values are such a
point (i.e. the catalogue errors and correlations describe them, and the integer ellipsoid
contains the catalogue ellipsoid), Kepler's third law and the dark-companion photocentre model.
-/

namespace GaiaPhysics
open GaiaCore

lemma corrD_pos : (0 : ℝ) < (corrD : ℝ) := by unfold corrD; norm_num

theorem forceNat_eq {α : Type} (n : ℕ) (f : ℕ → α) : forceNat n f = f n := by
  cases n <;> rfl

theorem allBelow_spec (p : ℕ → Bool) :
    ∀ n : ℕ, allBelow n p = true → ∀ i : ℕ, i < n → p i = true := by
  intro n
  induction n with
  | zero =>
    intro _ i hi
    exact absurd hi (Nat.not_lt_zero i)
  | succ k ih =>
    intro h i hi
    simp only [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge i k with h' | h'
    · exact ih h.2 i h'
    · have hik : i = k := by omega
      rw [hik]
      exact h.1

/-- x² ≤ r² with r ≥ 0 gives -r ≤ x ≤ r. -/
theorem bounds_of_sq_le {x r : ℝ} (hr : 0 ≤ r) (h : x ^ 2 ≤ r ^ 2) : -r ≤ x ∧ x ≤ r := by
  constructor
  · by_contra hlt
    push_neg at hlt
    nlinarith
  · by_contra hlt
    push_neg at hlt
    nlinarith

theorem linLo_le (l : ℤ) (v : Iv) (z : ℝ) (hlo : (v.lo : ℝ) ≤ z) (hhi : z ≤ (v.hi : ℝ)) :
    ((linLo l v : ℤ) : ℝ) ≤ (l : ℝ) * z := by
  unfold linLo
  push_cast
  rcases le_total 0 (l : ℝ) with hl | hl
  · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hlo hl)
  · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hhi hl)

theorem linHi_ge (l : ℤ) (v : Iv) (z : ℝ) (hlo : (v.lo : ℝ) ≤ z) (hhi : z ≤ (v.hi : ℝ)) :
    (l : ℝ) * z ≤ ((linHi l v : ℤ) : ℝ) := by
  unfold linHi
  push_cast
  rcases le_total 0 (l : ℝ) with hl | hl
  · exact le_trans (mul_le_mul_of_nonneg_left hhi hl) (le_max_right _ _)
  · exact le_trans (mul_le_mul_of_nonpos_left hlo hl) (le_max_left _ _)

/-- `ratio_gt` for bounds scaled by D:
    if d·pN³·qN² < aN³·Kyr²·c·D² with aN ≤ D·a₀, D·ϖ ≤ pN, D·P ≤ qN, then d/c < (a₀/ϖ)³/(P/Kyr)². -/
theorem ratio_gt_scaled {aN pN qN a0 plx P c d D : ℝ}
    (hD : 0 < D) (hc : 0 < c) (hd : 0 ≤ d) (haN : 0 ≤ aN)
    (h : d * pN ^ 3 * qN ^ 2 < aN ^ 3 * (Kyr : ℝ) ^ 2 * c * D ^ 2)
    (ha : aN ≤ D * a0) (hplx : 0 < plx) (hpN : D * plx ≤ pN)
    (hP : 0 < P) (hqN : D * P ≤ qN) :
    d / c < (a0 / plx) ^ 3 / (P / Kyr) ^ 2 := by
  have hK := kyr_pos
  have hplx' := hplx.ne'
  have hP' := hP.ne'
  have hK' := hK.ne'
  have e : (a0 / plx) ^ 3 / (P / Kyr) ^ 2 = a0 ^ 3 * (Kyr : ℝ) ^ 2 / (plx ^ 3 * P ^ 2) := by
    field_simp
  rw [e, div_lt_div_iff₀ hc (by positivity)]
  have hp0 : 0 ≤ D * plx := (mul_pos hD hplx).le
  have hq0 : 0 ≤ D * P := (mul_pos hD hP).le
  have h1 : (D * plx) ^ 3 * (D * P) ^ 2 ≤ pN ^ 3 * qN ^ 2 :=
    mul_le_mul (pow_le_pow_left₀ hp0 hpN 3) (pow_le_pow_left₀ hq0 hqN 2)
      (pow_nonneg hq0 2) (pow_nonneg (le_trans hp0 hpN) 3)
  have h2 : aN ^ 3 ≤ (D * a0) ^ 3 := pow_le_pow_left₀ haN ha 3
  have h3 : d * ((D * plx) ^ 3 * (D * P) ^ 2) ≤ d * (pN ^ 3 * qN ^ 2) :=
    mul_le_mul_of_nonneg_left h1 hd
  have h4 : aN ^ 3 * ((Kyr : ℝ) ^ 2 * c * D ^ 2) ≤ (D * a0) ^ 3 * ((Kyr : ℝ) ^ 2 * c * D ^ 2) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  have h5 : D ^ 5 * (d * (plx ^ 3 * P ^ 2)) < D ^ 5 * (a0 ^ 3 * (Kyr : ℝ) ^ 2 * c) := by
    have e1 : D ^ 5 * (d * (plx ^ 3 * P ^ 2)) = d * ((D * plx) ^ 3 * (D * P) ^ 2) := by ring
    have e2 : D ^ 5 * (a0 ^ 3 * (Kyr : ℝ) ^ 2 * c)
        = (D * a0) ^ 3 * ((Kyr : ℝ) ^ 2 * c * D ^ 2) := by ring
    rw [e1, e2]
    calc d * ((D * plx) ^ 3 * (D * P) ^ 2) ≤ d * (pN ^ 3 * qN ^ 2) := h3
      _ = d * pN ^ 3 * qN ^ 2 := by ring
      _ < aN ^ 3 * (Kyr : ℝ) ^ 2 * c * D ^ 2 := h
      _ = aN ^ 3 * ((Kyr : ℝ) ^ 2 * c * D ^ 2) := by ring
      _ ≤ (D * a0) ^ 3 * ((Kyr : ℝ) ^ 2 * c * D ^ 2) := h4
  have h6 := lt_of_mul_lt_mul_left h5 (by positivity : (0 : ℝ) ≤ D ^ 5)
  linarith

/-- One grid cell with a validated bound s on |z₃|. -/
theorem corr_mass_sound (c : CorrA0) (v1 v2 : Iv) (s tNum tDen : ℕ)
    (hok : corrMassOk c v1 v2 s tNum tDen = true) (htD : 0 < tDen)
    (a0 plx P M₁ M₂ a z1 z2 z3 : ℝ)
    (h1lo : (v1.lo : ℝ) ≤ z1) (h1hi : z1 ≤ (v1.hi : ℝ))
    (h2lo : (v2.lo : ℝ) ≤ z2) (h2hi : z2 ≤ (v2.hi : ℝ))
    (hz : z1 ^ 2 + z2 ^ 2 + z3 ^ 2 ≤ (c.r : ℝ) ^ 2)
    (ha0 : (c.a0C : ℝ) + (c.l11 : ℝ) * z1 ≤ (corrD : ℝ) * a0)
    (hper : (corrD : ℝ) * P ≤ (c.perC : ℝ) + (c.l21 : ℝ) * z1 + (c.l22 : ℝ) * z2)
    (hpar : (corrD : ℝ) * plx
      ≤ (c.plxC : ℝ) + (c.l31 : ℝ) * z1 + (c.l32 : ℝ) * z2 + (c.l33 : ℝ) * z3)
    (hbA : (c.a0Lo : ℝ) ≤ a0) (hbp : plx ≤ (c.plxHi : ℝ)) (hbP : P ≤ (c.periodHi : ℝ))
    (hplx : 0 < plx) (hP : 0 < P) (h₁ : 0 ≤ M₁) (h₂ : 0 < M₂)
    (kepler : a ^ 3 / (P / Kyr) ^ 2 = M₁ + M₂)
    (dark : a0 / plx = a * M₂ / (M₁ + M₂)) :
    (tNum : ℝ) / tDen < M₂ := by
  simp only [corrMassOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hs, haN⟩, -⟩, -⟩, hmain⟩ := hok
  have hD0 := corrD_pos
  -- |z₃| ≤ s
  have hsR : (c.r : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 + ((v1.sqMin : ℝ) + (v2.sqMin : ℝ)) := by
    exact_mod_cast hs
  have hm1 := Iv.sqMin_le v1 z1 h1lo h1hi
  have hm2 := Iv.sqMin_le v2 z2 h2lo h2hi
  have hz3 : z3 ^ 2 ≤ (s : ℝ) ^ 2 := by linarith
  have hz3s : z3 ≤ (s : ℝ) := (bounds_of_sq_le (Nat.cast_nonneg s) hz3).2
  -- the three cell bounds
  have hA : ((c.aN v1 : ℤ) : ℝ) ≤ (corrD : ℝ) * a0 := by
    unfold CorrA0.aN
    push_cast
    refine max_le ?_ ?_
    · linarith [linLo_le c.l11 v1 z1 h1lo h1hi]
    · exact mul_le_mul_of_nonneg_left hbA hD0.le
  have hQ : (corrD : ℝ) * P ≤ ((c.qN v1 v2 : ℤ) : ℝ) := by
    unfold CorrA0.qN
    push_cast
    refine le_min ?_ ?_
    · linarith [linHi_ge c.l21 v1 z1 h1lo h1hi, linHi_ge c.l22 v2 z2 h2lo h2hi]
    · exact mul_le_mul_of_nonneg_left hbP hD0.le
  have hl33 : (c.l33 : ℝ) * z3 ≤ (c.l33 : ℝ) * (s : ℝ) :=
    mul_le_mul_of_nonneg_left hz3s (Nat.cast_nonneg _)
  have hPp : (corrD : ℝ) * plx ≤ ((c.pN v1 v2 s : ℤ) : ℝ) := by
    unfold CorrA0.pN
    push_cast
    refine le_min ?_ ?_
    · linarith [linHi_ge c.l31 v1 z1 h1lo h1hi, linHi_ge c.l32 v2 z2 h2lo h2hi]
    · exact mul_le_mul_of_nonneg_left hbp hD0.le
  -- the integer inequality, over ℝ
  have haNR : (0 : ℝ) ≤ ((c.aN v1 : ℤ) : ℝ) := by exact_mod_cast haN
  have hR : (tNum : ℝ) * ((c.pN v1 v2 s : ℤ) : ℝ) ^ 3 * ((c.qN v1 v2 : ℤ) : ℝ) ^ 2
      < ((c.aN v1 : ℤ) : ℝ) ^ 3 * (Kyr : ℝ) ^ 2 * (tDen : ℝ) * (corrD : ℝ) ^ 2 := by
    exact_mod_cast hmain
  have htDR : (0 : ℝ) < (tDen : ℝ) := by exact_mod_cast htD
  have hf := ratio_gt_scaled hD0 htDR (Nat.cast_nonneg tNum) haNR hR hA hplx hPp hP hQ
  have hPy : 0 < P / Kyr := div_pos hP kyr_pos
  rw [dark, massFn_of_kepler M₁ M₂ a (P / Kyr) h₁ h₂ hPy kepler] at hf
  exact lt_of_lt_of_le hf (companion_ge_massFn M₁ M₂ h₁ h₂)

/-- One grid cell: either it misses the ball (then no point of the ball is in it) or the
    mass check holds on it. -/
theorem corr_cell_sound (c : CorrA0) (v1 v2 : Iv) (tNum tDen : ℕ)
    (hok : corrCellOk c v1 v2 tNum tDen = true) (htD : 0 < tDen)
    (a0 plx P M₁ M₂ a z1 z2 z3 : ℝ)
    (h1lo : (v1.lo : ℝ) ≤ z1) (h1hi : z1 ≤ (v1.hi : ℝ))
    (h2lo : (v2.lo : ℝ) ≤ z2) (h2hi : z2 ≤ (v2.hi : ℝ))
    (hz : z1 ^ 2 + z2 ^ 2 + z3 ^ 2 ≤ (c.r : ℝ) ^ 2)
    (ha0 : (c.a0C : ℝ) + (c.l11 : ℝ) * z1 ≤ (corrD : ℝ) * a0)
    (hper : (corrD : ℝ) * P ≤ (c.perC : ℝ) + (c.l21 : ℝ) * z1 + (c.l22 : ℝ) * z2)
    (hpar : (corrD : ℝ) * plx
      ≤ (c.plxC : ℝ) + (c.l31 : ℝ) * z1 + (c.l32 : ℝ) * z2 + (c.l33 : ℝ) * z3)
    (hbA : (c.a0Lo : ℝ) ≤ a0) (hbp : plx ≤ (c.plxHi : ℝ)) (hbP : P ≤ (c.periodHi : ℝ))
    (hplx : 0 < plx) (hP : 0 < P) (h₁ : 0 ≤ M₁) (h₂ : 0 < M₂)
    (kepler : a ^ 3 / (P / Kyr) ^ 2 = M₁ + M₂)
    (dark : a0 / plx = a * M₂ / (M₁ + M₂)) :
    (tNum : ℝ) / tDen < M₂ := by
  simp only [corrCellOk, forceNat_eq, Bool.or_eq_true, decide_eq_true_eq] at hok
  rcases hok with hskip | hok
  · exfalso
    have hsk : (c.r : ℝ) ^ 2 < (v1.sqMin : ℝ) + (v2.sqMin : ℝ) := by exact_mod_cast hskip
    have hm1 := Iv.sqMin_le v1 z1 h1lo h1hi
    have hm2 := Iv.sqMin_le v2 z2 h2lo h2hi
    nlinarith [sq_nonneg z3]
  · exact corr_mass_sound c v1 v2 _ tNum tDen hok htD a0 plx P M₁ M₂ a z1 z2 z3
      h1lo h1hi h2lo h2hi hz ha0 hper hpar hbA hbp hbP hplx hP h₁ h₂ kepler dark

/-- Any z between the first edge e 0 and the last edge e (m+1) lies between two consecutive
    edges (the edges do not even have to be sorted). -/
theorem grid_cover (e : ℕ → ℤ) (z : ℝ) (h0 : ((e 0 : ℤ) : ℝ) ≤ z) :
    ∀ m : ℕ, z ≤ ((e (m + 1) : ℤ) : ℝ) →
      ∃ i : ℕ, i ≤ m ∧ ((e i : ℤ) : ℝ) ≤ z ∧ z ≤ ((e (i + 1) : ℤ) : ℝ) := by
  intro m
  induction m with
  | zero =>
    intro h
    exact ⟨0, le_refl 0, h0, h⟩
  | succ k ih =>
    intro h
    rcases le_total z ((e (k + 1) : ℤ) : ℝ) with hk | hk
    · obtain ⟨i, hi, h1, h2⟩ := ih hk
      exact ⟨i, Nat.le_succ_of_le hi, h1, h2⟩
    · exact ⟨k + 1, le_refl _, hk, h⟩

/-! ## Theorem 4 — dark companion, joint ellipsoid of (a₀, P, ϖ) (`massFnGtCorr`) -/

theorem corr_certificate_sound (c : CorrA0) (n tNum tDen : ℕ)
    (hcert : massFnGtCorr c n tNum tDen = true)
    (a0 plx P M₁ M₂ a z1 z2 z3 : ℝ)
    (hz : z1 ^ 2 + z2 ^ 2 + z3 ^ 2 ≤ (c.r : ℝ) ^ 2)
    (ha0 : (c.a0C : ℝ) + (c.l11 : ℝ) * z1 ≤ (corrD : ℝ) * a0)
    (hper : (corrD : ℝ) * P ≤ (c.perC : ℝ) + (c.l21 : ℝ) * z1 + (c.l22 : ℝ) * z2)
    (hpar : (corrD : ℝ) * plx
      ≤ (c.plxC : ℝ) + (c.l31 : ℝ) * z1 + (c.l32 : ℝ) * z2 + (c.l33 : ℝ) * z3)
    (hbA : (c.a0Lo : ℝ) ≤ a0) (hbp : plx ≤ (c.plxHi : ℝ)) (hbP : P ≤ (c.periodHi : ℝ))
    (hplx : 0 < plx) (hP : 0 < P) (h₁ : 0 ≤ M₁) (h₂ : 0 < M₂)
    (kepler : a ^ 3 / (P / Kyr) ^ 2 = M₁ + M₂)
    (dark : a0 / plx = a * M₂ / (M₁ + M₂)) :
    (tNum : ℝ) / tDen < M₂ := by
  simp only [massFnGtCorr, Bool.and_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨⟨hn, htD⟩, hall⟩ := hcert
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hr0 : (0 : ℝ) ≤ (c.r : ℝ) := Nat.cast_nonneg _
  have hz1 : z1 ^ 2 ≤ (c.r : ℝ) ^ 2 := by nlinarith [sq_nonneg z2, sq_nonneg z3]
  have hz2 : z2 ^ 2 ≤ (c.r : ℝ) ^ 2 := by nlinarith [sq_nonneg z1, sq_nonneg z3]
  have b1 := bounds_of_sq_le hr0 hz1
  have b2 := bounds_of_sq_le hr0 hz2
  -- first and last grid edges are -r and r
  have e0 : ((corrEdge c.r (m + 1) 0 : ℤ) : ℝ) = -(c.r : ℝ) := by
    simp [corrEdge]
  have e1 : ((corrEdge c.r (m + 1) (m + 1) : ℤ) : ℝ) = (c.r : ℝ) := by
    unfold corrEdge
    rw [Nat.mul_div_cancel _ (show 0 < m + 1 by omega)]
    push_cast
    ring
  have h10 : ((corrEdge c.r (m + 1) 0 : ℤ) : ℝ) ≤ z1 := by rw [e0]; exact b1.1
  have h11 : z1 ≤ ((corrEdge c.r (m + 1) (m + 1) : ℤ) : ℝ) := by rw [e1]; exact b1.2
  have h20 : ((corrEdge c.r (m + 1) 0 : ℤ) : ℝ) ≤ z2 := by rw [e0]; exact b2.1
  have h21 : z2 ≤ ((corrEdge c.r (m + 1) (m + 1) : ℤ) : ℝ) := by rw [e1]; exact b2.2
  obtain ⟨i, hi, hi1, hi2⟩ := grid_cover (corrEdge c.r (m + 1)) z1 h10 m h11
  obtain ⟨j, hj, hj1, hj2⟩ := grid_cover (corrEdge c.r (m + 1)) z2 h20 m h21
  have hrow := allBelow_spec _ _ hall i (by omega)
  have hcell : corrCellOk c (corrCell c.r (m + 1) i) (corrCell c.r (m + 1) j) tNum tDen = true :=
    allBelow_spec _ _ hrow j (by omega)
  exact corr_cell_sound c (corrCell c.r (m + 1) i) (corrCell c.r (m + 1) j) tNum tDen hcell htD
    a0 plx P M₁ M₂ a z1 z2 z3 hi1 hi2 hj1 hj2 hz ha0 hper hpar hbA hbp hbP hplx hP h₁ h₂ kepler dark

#print axioms corr_certificate_sound

/-! ## Theorem 9 — luminous companion, joint ellipsoid of (a₀, P, ϖ) (`massGtLumCorr`)

`massFnGtCorr` is a statement about the photocentre mass function f₀ = (a₀/ϖ)³/(P/Kyr)² alone:
`corr_ratio_sound` recovers it from Theorem 4 by taking M₁ = 0, M₂ = f₀. The luminous
certificate is two such bounds, fed to `companion_gt_luminous` exactly as in Theorem 2.
Hypotheses outside Lean: the true (a₀, P, ϖ) is a point of the ellipsoid and of the box, a₀ > 0,
Kepler's third law, the photocentre model with light fraction β ≤ b/1000, and the primary mass
within [ml, mh]/1000. -/

theorem self_eq_mul_div (x F : ℝ) (hF : F ≠ 0) : x = x * F / F := by
  rw [mul_div_assoc, div_self hF, mul_one]

/-- A `true` correlation-aware certificate bounds the photocentre mass function itself. -/
theorem corr_ratio_sound (c : CorrA0) (n tNum tDen : ℕ)
    (hcert : massFnGtCorr c n tNum tDen = true)
    (a0 plx P z1 z2 z3 : ℝ)
    (hz : z1 ^ 2 + z2 ^ 2 + z3 ^ 2 ≤ (c.r : ℝ) ^ 2)
    (ha0 : (c.a0C : ℝ) + (c.l11 : ℝ) * z1 ≤ (corrD : ℝ) * a0)
    (hper : (corrD : ℝ) * P ≤ (c.perC : ℝ) + (c.l21 : ℝ) * z1 + (c.l22 : ℝ) * z2)
    (hpar : (corrD : ℝ) * plx
      ≤ (c.plxC : ℝ) + (c.l31 : ℝ) * z1 + (c.l32 : ℝ) * z2 + (c.l33 : ℝ) * z3)
    (hbA : (c.a0Lo : ℝ) ≤ a0) (hbp : plx ≤ (c.plxHi : ℝ)) (hbP : P ≤ (c.periodHi : ℝ))
    (hplx : 0 < plx) (hP : 0 < P) (ha0pos : 0 < a0) :
    (tNum : ℝ) / tDen < (a0 / plx) ^ 3 / (P / Kyr) ^ 2 := by
  have hPy : 0 < P / Kyr := div_pos hP kyr_pos
  have hF : 0 < (a0 / plx) ^ 3 / (P / Kyr) ^ 2 :=
    div_pos (pow_pos (div_pos ha0pos hplx) 3) (pow_pos hPy 2)
  exact corr_certificate_sound c n tNum tDen hcert a0 plx P 0 ((a0 / plx) ^ 3 / (P / Kyr) ^ 2)
    (a0 / plx) z1 z2 z3 hz ha0 hper hpar hbA hbp hbP hplx hP (le_refl 0) hF
    (zero_add _).symm
    (by rw [zero_add]; exact self_eq_mul_div _ _ hF.ne')

theorem lum_corr_certificate_sound (c : CorrA0) (n t ml mh b : ℕ)
    (hcert : massGtLumCorr c n t ml mh b = true)
    (a0 plx P M₁ M₂ a β z1 z2 z3 : ℝ)
    (hz : z1 ^ 2 + z2 ^ 2 + z3 ^ 2 ≤ (c.r : ℝ) ^ 2)
    (ha0 : (c.a0C : ℝ) + (c.l11 : ℝ) * z1 ≤ (corrD : ℝ) * a0)
    (hper : (corrD : ℝ) * P ≤ (c.perC : ℝ) + (c.l21 : ℝ) * z1 + (c.l22 : ℝ) * z2)
    (hpar : (corrD : ℝ) * plx
      ≤ (c.plxC : ℝ) + (c.l31 : ℝ) * z1 + (c.l32 : ℝ) * z2 + (c.l33 : ℝ) * z3)
    (hbA : (c.a0Lo : ℝ) ≤ a0) (hbp : plx ≤ (c.plxHi : ℝ)) (hbP : P ≤ (c.periodHi : ℝ))
    (hplx : 0 < plx) (hP : 0 < P) (ha0pos : 0 < a0)
    (hM₁lo : (ml : ℝ) / 1000 ≤ M₁) (hM₁hi : M₁ ≤ (mh : ℝ) / 1000) (hM₂ : 0 < M₂)
    (hβ0 : 0 ≤ β) (hβ : β ≤ (b : ℝ) / 1000)
    (kepler : a ^ 3 = (M₁ + M₂) * (P / Kyr) ^ 2)
    (photo : a0 / plx = a * |M₂ / (M₁ + M₂) - β|) :
    (t : ℝ) / 1000 < M₂ := by
  simp only [massGtLumCorr, Bool.and_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨⟨⟨ht, -⟩, hD⟩, hL⟩ := hcert
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hmlR : (0 : ℝ) ≤ ml := Nat.cast_nonneg _
  have hsum : (0 : ℝ) < ml + t := by linarith
  have fD : (t : ℝ) ^ 3 / (1000 * ((ml : ℝ) + t) ^ 2) < (a0 / plx) ^ 3 / (P / Kyr) ^ 2 := by
    have h := corr_ratio_sound c n (t ^ 3) (1000 * (ml + t) ^ 2) hD a0 plx P z1 z2 z3
      hz ha0 hper hpar hbA hbp hbP hplx hP ha0pos
    first
      | exact_mod_cast h
      | (push_cast at h; exact h)
  have fL : ((mh : ℝ) + t) * (b : ℝ) ^ 3 / (1000 : ℝ) ^ 4 < (a0 / plx) ^ 3 / (P / Kyr) ^ 2 := by
    have h := corr_ratio_sound c n ((mh + t) * b ^ 3) (1000 ^ 4) hL a0 plx P z1 z2 z3
      hz ha0 hper hpar hbA hbp hbP hplx hP ha0pos
    first
      | exact_mod_cast h
      | (push_cast at h; exact h)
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

#print axioms lum_corr_certificate_sound

end GaiaPhysics
