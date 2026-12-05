import Mathlib
import GaiaCore
import GaiaPhysics.Soundness
import GaiaPhysics.Triple

/-!
# GaiaPhysics.TripleFloor

A sharper version of the two-star bound of `GaiaPhysics.Triple`, for visible stars on the main
sequence. `two_star_excluded` needs f₀ > M₁, which a 1.4 M☉ companion reaches only for visible
stars below about 0.65 M☉. Here the companion stars are required to follow a floor on
main-sequence light, and the bound drops to f₀ ≤ (2/5)·M₁.

`MainSeqLike M₁ L₁ m l` says that a companion star of mass m and light l (same passband as L₁) is
no fainter than a main-sequence star would be next to a main-sequence visible star (M₁, L₁):
* `heavy`: at least as massive as the visible star → at least as bright per unit mass;
* `light`: no more massive than the visible star → no brighter per unit mass;
* `f50 … f90`: at least 0.5, 0.6, 0.7, 0.8, 0.9 of the visible star's mass → at least
  0.5⁶, 0.6⁶, 0.7⁶, 0.8⁶, 0.9⁶ of its light (a floor equivalent to L ∝ m⁶ at those five masses).
A star of zero mass and zero light satisfies all of these, so a single companion star is the
case m_b = l_b = 0.

These are assumptions about stars, not theorems. They can fail when the visible star is evolved
(then L₁ is not a main-sequence value), for pre-main-sequence or stripped companions, and for
compact objects, which is the point: a companion that violates the bound is not one or two
main-sequence stars.

Result: `two_star_floor_photocentre_le`, f₀ ≤ (2/5)·M₁, and `two_star_excluded_floor`: a
`massFnGtA0` certificate whose threshold is at least (2/5)·M₁ is incompatible with every such
companion. The constant is not sharp: only the heavier star's light is used, in five mass bands.
-/

namespace GaiaPhysics
open GaiaCore

/-- A companion star (m, l) that is no fainter than a main-sequence star next to a
main-sequence visible star (M₁, L₁). See the file header. -/
structure MainSeqLike (M₁ L₁ m l : ℝ) : Prop where
  heavy : M₁ ≤ m → L₁ * m ≤ l * M₁
  light : m ≤ M₁ → l * M₁ ≤ L₁ * m
  f50 : 1 / 2 * M₁ ≤ m → 1 / 64 * L₁ ≤ l
  f60 : 3 / 5 * M₁ ≤ m → 729 / 15625 * L₁ ≤ l
  f70 : 7 / 10 * M₁ ≤ m → 117649 / 1000000 * L₁ ≤ l
  f80 : 4 / 5 * M₁ ≤ m → 4096 / 15625 * L₁ ≤ l
  f90 : 9 / 10 * M₁ ≤ m → 531441 / 1000000 * L₁ ≤ l

/-- W·x³ ≤ c/4 when 0 ≤ x ≤ c/W and x ≤ 1/2. -/
theorem cube_le_quarter {W c x : ℝ} (hW : 0 < W) (hc0 : 0 ≤ c) (hx0 : 0 ≤ x)
    (hx : x ≤ c / W) (hhalf : x ≤ 1 / 2) : W * x ^ 3 ≤ c / 4 := by
  have h1 : x * W ≤ c := (le_div_iff₀ hW).mp hx
  have h2 : x ^ 2 ≤ 1 / 4 := by
    nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hhalf)]
  have h3 : W * x ^ 3 = x * W * x ^ 2 := by ring
  rw [h3]
  have h4 : x * W * x ^ 2 ≤ c * (1 / 4) := mul_le_mul h1 h2 (sq_nonneg x) hc0
  linarith

/-- The heavier of two stars carries at least half the total mass, so a light floor that applies
above μ·M₁ applies to the pair once its total mass is at least 2·μ·M₁. -/
theorem heavier_floor {M₁ L₁ ma mb la lb μ lam : ℝ} (hla : 0 ≤ la) (hlb : 0 ≤ lb)
    (hFa : μ * M₁ ≤ ma → lam * L₁ ≤ la) (hFb : μ * M₁ ≤ mb → lam * L₁ ≤ lb)
    (h : 2 * (μ * M₁) ≤ ma + mb) : lam * L₁ ≤ la + lb := by
  rcases le_total mb ma with h' | h'
  · have h1 := hFa (by linarith)
    linarith
  · have h1 := hFb (by linarith)
    linarith

/-- One mass band. If the companion has total mass at most qhi·M₁ and total light at least
lam·L₁, and holds no larger a share of the light than of the mass, then
(M₁+M₂)·|B − β|³ ≤ (2/5)·M₁, provided the numerical side conditions hold: bβ is a lower bound
on lam/(1+lam), bB an upper bound on qhi/(1+qhi), K an upper bound on (bB − bβ)³, and
(1 + qhi)·K ≤ 2/5. -/
theorem band_le (lam bβ bB K qhi : ℝ) {M₁ M₂ L₁ S : ℝ}
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hL₁ : 0 < L₁)
    (hlam : 0 ≤ lam) (hS : lam * L₁ ≤ S) (hq : M₂ ≤ qhi * M₁)
    (hβB : S / (L₁ + S) ≤ M₂ / (M₁ + M₂))
    (hbβ1 : bβ ≤ 1) (h1 : bβ ≤ lam * (1 - bβ))
    (hbB1 : bB ≤ 1) (h2 : qhi * (1 - bB) ≤ bB)
    (hK0 : 0 ≤ K) (hK : (bB - bβ) ^ 3 ≤ K) (hC : (1 + qhi) * K ≤ 2 / 5) :
    (M₁ + M₂) * |M₂ / (M₁ + M₂) - S / (L₁ + S)| ^ 3 ≤ 2 / 5 * M₁ := by
  have hM : 0 < M₁ + M₂ := by linarith
  have hS0 : 0 ≤ S := le_trans (mul_nonneg hlam hL₁.le) hS
  have hLS : 0 < L₁ + S := by linarith
  have hβ : bβ ≤ S / (L₁ + S) := by
    rw [le_div_iff₀ hLS]
    nlinarith [mul_le_mul_of_nonneg_left hS (sub_nonneg.mpr hbβ1),
      mul_le_mul_of_nonneg_right h1 hL₁.le]
  have hB : M₂ / (M₁ + M₂) ≤ bB := by
    rw [div_le_iff₀ hM]
    nlinarith [mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hbB1),
      mul_le_mul_of_nonneg_right h2 hM₁.le]
  have hx0 : 0 ≤ M₂ / (M₁ + M₂) - S / (L₁ + S) := by linarith
  have hx : M₂ / (M₁ + M₂) - S / (L₁ + S) ≤ bB - bβ := by linarith
  rw [abs_of_nonneg hx0]
  have h3 : (M₂ / (M₁ + M₂) - S / (L₁ + S)) ^ 3 ≤ K :=
    le_trans (pow_le_pow_left₀ hx0 hx 3) hK
  have h4 : (M₁ + M₂) * (M₂ / (M₁ + M₂) - S / (L₁ + S)) ^ 3 ≤ (M₁ + M₂) * K :=
    mul_le_mul_of_nonneg_left h3 hM.le
  have h5 : M₂ * K ≤ qhi * M₁ * K := mul_le_mul_of_nonneg_right hq hK0
  have h6 : M₁ * ((1 + qhi) * K) ≤ M₁ * (2 / 5) := mul_le_mul_of_nonneg_left hC hM₁.le
  nlinarith [h4, h5, h6]

/-- **Two-star bound with a main-sequence light floor.** A companion made of one or two stars
that are `MainSeqLike` gives a photocentre mass function a₀³/P² of at most (2/5)·M₁. -/
theorem two_star_floor_photocentre_le
    (M₁ L₁ ma mb la lb a P a₀ : ℝ)
    (hM₁ : 0 < M₁) (hL₁ : 0 < L₁)
    (hma : 0 ≤ ma) (hmb : 0 ≤ mb) (hM₂pos : 0 < ma + mb)
    (hla : 0 ≤ la) (hlb : 0 ≤ lb)
    (hA : MainSeqLike M₁ L₁ ma la) (hB : MainSeqLike M₁ L₁ mb lb)
    (hP : 0 < P)
    (kepler : a ^ 3 = (M₁ + (ma + mb)) * P ^ 2)
    (photo : a₀ = a * |(ma + mb) / (M₁ + (ma + mb)) - (la + lb) / (L₁ + (la + lb))|) :
    a₀ ^ 3 / P ^ 2 ≤ 2 / 5 * M₁ := by
  obtain ⟨M₂, hM₂def⟩ : ∃ M₂ : ℝ, M₂ = ma + mb := ⟨_, rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = la + lb := ⟨_, rfl⟩
  rw [← hM₂def] at kepler photo hM₂pos
  rw [← hSdef] at photo
  have hM : 0 < M₁ + M₂ := by linarith
  have hS0 : 0 ≤ S := by
    rw [hSdef]
    linarith
  have hLS : 0 < L₁ + S := by linarith
  have hP2 : P ^ 2 ≠ 0 := by positivity
  have hX : ∀ x : ℝ, (a * x) ^ 3 / P ^ 2 = (M₁ + M₂) * x ^ 3 := by
    intro x
    rw [mul_pow, kepler]
    field_simp
  rw [photo, hX]
  have hB0 : 0 ≤ M₂ / (M₁ + M₂) := div_nonneg hM₂pos.le hM.le
  have hβ0 : 0 ≤ S / (L₁ + S) := div_nonneg hS0 hLS.le
  have hβ1 : S / (L₁ + S) ≤ 1 := by
    rw [div_le_one hLS]
    linarith
  have hsum : M₂ / (M₁ + M₂) + M₁ / (M₁ + M₂) = 1 := by
    rw [← add_div, add_comm M₂ M₁, div_self hM.ne']
  by_cases hbig : M₁ < ma ∨ M₁ < mb
  · -- a companion star is heavier than the visible star: |B − β| ≤ M₁/(M₁+M₂) ≤ 1/2
    have hM21 : M₁ < M₂ := by
      rcases hbig with h | h <;> linarith
    have hl : L₁ * M₂ ≤ 2 * M₁ * S := by
      rcases le_total mb ma with h | h
      · have h1 : M₁ ≤ ma := by
          rcases hbig with h' | h' <;> linarith
        have hA1 := hA.heavy h1
        rw [hM₂def, hSdef]
        nlinarith [hA1, mul_le_mul_of_nonneg_left h hL₁.le, mul_nonneg hM₁.le hlb]
      · have h1 : M₁ ≤ mb := by
          rcases hbig with h' | h' <;> linarith
        have hB1 := hB.heavy h1
        rw [hM₂def, hSdef]
        nlinarith [hB1, mul_le_mul_of_nonneg_left h hL₁.le, mul_nonneg hM₁.le hla]
    have hlf := light_fraction_ge hM₁ hM₂pos hL₁ hS0 hl
    have hd : (M₂ - M₁) / (M₁ + M₂) ≤ M₂ / (2 * M₁ + M₂) := by
      rw [div_le_div_iff₀ hM (by linarith)]
      nlinarith [sq_nonneg M₁]
    have e : M₂ / (M₁ + M₂) - M₁ / (M₁ + M₂) = (M₂ - M₁) / (M₁ + M₂) := by
      rw [sub_div]
    have hx : |M₂ / (M₁ + M₂) - S / (L₁ + S)| ≤ M₁ / (M₁ + M₂) := by
      rw [abs_le]
      constructor <;> linarith
    have hhalf : M₁ / (M₁ + M₂) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hM (by norm_num)]
      linarith
    have h := cube_le_quarter hM hM₁.le (abs_nonneg _) hx (le_trans hx hhalf)
    linarith
  · -- both companion stars are no heavier than the visible star: β ≤ B
    have ha1 : ma ≤ M₁ := by
      by_contra h
      exact hbig (Or.inl (not_le.mp h))
    have hb1 : mb ≤ M₁ := by
      by_contra h
      exact hbig (Or.inr (not_le.mp h))
    have hSle : S * M₁ ≤ L₁ * M₂ := by
      rw [hSdef, hM₂def]
      nlinarith [hA.light ha1, hB.light hb1]
    have hβB : S / (L₁ + S) ≤ M₂ / (M₁ + M₂) := by
      rw [div_le_div_iff₀ hLS hM]
      nlinarith [hSle]
    by_cases h1 : M₂ ≤ M₁
    · -- companion no heavier than the visible star: even if dark, f₀ ≤ M₁/4
      have hBhalf : M₂ / (M₁ + M₂) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hM (by norm_num)]
        linarith
      have hx : |M₂ / (M₁ + M₂) - S / (L₁ + S)| ≤ M₂ / (M₁ + M₂) := by
        rw [abs_le]
        constructor <;> linarith
      have h := cube_le_quarter hM hM₂pos.le (abs_nonneg _) hx (le_trans hx hBhalf)
      linarith
    · -- M₁ < M₂ ≤ 2·M₁: five bands, the heavier star supplies the light floor
      have h1' : M₁ < M₂ := not_le.mp h1
      have h22 : M₂ ≤ 2 * M₁ := by linarith
      by_cases hq1 : M₂ ≤ 6 / 5 * M₁
      · exact band_le (1 / 64) (15 / 1000) (546 / 1000) (150 / 1000) (6 / 5) hM₁ hM₂pos hL₁
          (by norm_num)
          (by rw [hSdef]; exact heavier_floor hla hlb hA.f50 hB.f50 (by linarith))
          hq1 hβB (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)
      · have hq1' : 6 / 5 * M₁ < M₂ := not_le.mp hq1
        by_cases hq2 : M₂ ≤ 7 / 5 * M₁
        · exact band_le (729 / 15625) (44 / 1000) (584 / 1000) (158 / 1000) (7 / 5) hM₁ hM₂pos hL₁
            (by norm_num)
            (by rw [hSdef]; exact heavier_floor hla hlb hA.f60 hB.f60 (by linarith))
            hq2 hβB (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num)
        · have hq2' : 7 / 5 * M₁ < M₂ := not_le.mp hq2
          by_cases hq3 : M₂ ≤ 8 / 5 * M₁
          · exact band_le (117649 / 1000000) (105 / 1000) (616 / 1000) (134 / 1000) (8 / 5)
              hM₁ hM₂pos hL₁ (by norm_num)
              (by rw [hSdef]; exact heavier_floor hla hlb hA.f70 hB.f70 (by linarith))
              hq3 hβB (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num)
          · have hq3' : 8 / 5 * M₁ < M₂ := not_le.mp hq3
            by_cases hq4 : M₂ ≤ 9 / 5 * M₁
            · exact band_le (4096 / 15625) (207 / 1000) (643 / 1000) (83 / 1000) (9 / 5)
                hM₁ hM₂pos hL₁ (by norm_num)
                (by rw [hSdef]; exact heavier_floor hla hlb hA.f80 hB.f80 (by linarith))
                hq4 hβB (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by norm_num) (by norm_num)
            · have hq4' : 9 / 5 * M₁ < M₂ := not_le.mp hq4
              exact band_le (531441 / 1000000) (347 / 1000) (667 / 1000) (33 / 1000) 2
                hM₁ hM₂pos hL₁ (by norm_num)
                (by rw [hSdef]; exact heavier_floor hla hlb hA.f90 hB.f90 (by linarith))
                h22 hβB (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by norm_num) (by norm_num)

/-- **Theorem 8.** A `massFnGtA0` certificate whose threshold is at least (2/5) of the visible
star's mass is incompatible with every companion of one or two `MainSeqLike` stars.
Units as in `two_star_excluded`. -/
theorem two_star_excluded_floor (o : OrbitA0) (tNum tDen : ℕ)
    (hcert : massFnGtA0 o tNum tDen = true)
    (a0 plx P M₁ L₁ ma mb la lb a : ℝ)
    (ha0 : (o.a0Lo : ℝ) ≤ a0) (hplx : 0 < plx) (hplxHi : plx ≤ o.plxHi)
    (hP : 0 < P) (hPHi : P ≤ o.periodHi)
    (hM₁ : 0 < M₁) (hM₁hi : 2 / 5 * M₁ ≤ (tNum : ℝ) / tDen) (hL₁ : 0 < L₁)
    (hma : 0 ≤ ma) (hmb : 0 ≤ mb) (hM₂ : 0 < ma + mb)
    (hla : 0 ≤ la) (hlb : 0 ≤ lb)
    (hA : MainSeqLike M₁ L₁ ma la) (hB : MainSeqLike M₁ L₁ mb lb)
    (kepler : a ^ 3 = (M₁ + (ma + mb)) * (P / Kyr) ^ 2)
    (photo : a0 / plx = a * |(ma + mb) / (M₁ + (ma + mb)) - (la + lb) / (L₁ + (la + lb))|) :
    False := by
  obtain ⟨-, -, htD, h⟩ := massFnGtA0_spec hcert
  have hR : (tNum : ℝ) * (o.plxHi : ℝ) ^ 3 * (o.periodHi : ℝ) ^ 2
      < (o.a0Lo : ℝ) ^ 3 * (Kyr : ℝ) ^ 2 * tDen := by
    exact_mod_cast h
  have hf := ratio_gt (by exact_mod_cast htD) (Nat.cast_nonneg _) hR ha0 hplx hplxHi hP hPHi
  have hPy : 0 < P / Kyr := div_pos hP kyr_pos
  have hle := two_star_floor_photocentre_le M₁ L₁ ma mb la lb a (P / Kyr) (a0 / plx) hM₁ hL₁
    hma hmb hM₂ hla hlb hA hB hPy kepler photo
  linarith

#print axioms two_star_floor_photocentre_le
#print axioms two_star_excluded_floor

end GaiaPhysics
