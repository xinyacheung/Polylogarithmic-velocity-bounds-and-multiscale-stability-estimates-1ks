import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Set Filter
open scoped ContDiff

namespace KS.Stability

/-- Smooth one-sided floor used for the actual sampled half-jump. -/
noncomputable def flankAmplitudeFloor (x : ℝ) : ℝ :=
  1+Real.smoothTransition (x-1)*(x-1)

theorem flankAmplitudeFloor_contDiff : ContDiff ℝ (⊤ : ℕ∞) flankAmplitudeFloor :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (contDiff_id.sub contDiff_const))

theorem flankAmplitudeFloor_on_core {x : ℝ} (hx : x ≤ 1) : flankAmplitudeFloor x = 1 := by
  simp [flankAmplitudeFloor,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx)]

theorem flankAmplitudeFloor_on_large {x : ℝ} (hx : 2 ≤ x) : flankAmplitudeFloor x = x := by
  rw [flankAmplitudeFloor, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem flankAmplitudeFloor_ge_one (x : ℝ) : 1 ≤ flankAmplitudeFloor x := by
  rcases le_or_gt x 1 with h|h
  · rw [flankAmplitudeFloor_on_core h]
  · exact le_add_of_nonneg_right (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr h.le))

/-- The normalized quartic reference on its prescribed core, with a
common positive smooth extension outside the two tails. -/
noncomputable def flankReferenceProfile (r₀ r₁ x : ℝ) : ℝ :=
  let η := Real.smoothTransition ((x^2-r₀^2)/(r₁^2-r₀^2))
  (1-η)*(1-3*x^4/20)+η*(17/20)

theorem flankReferenceProfile_contDiff (r₀ r₁ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (flankReferenceProfile r₀ r₁) := by
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (x^2-r₀^2)/(r₁^2-r₀^2)) :=
    ((contDiff_id.pow 2).sub contDiff_const).div_const _
  have hs := Real.smoothTransition.contDiff.comp hd
  exact ((contDiff_const.sub hs).mul ((contDiff_const.sub
    ((contDiff_const.mul (contDiff_id.pow 4)).div_const (20 : ℝ))))).add (hs.mul contDiff_const)

theorem flankReferenceProfile_on_core {r₀ r₁ x : ℝ} (h₀ : 0 ≤ r₀)
    (h₁ : r₀ < r₁) (hx : |x| ≤ r₀) :
    flankReferenceProfile r₀ r₁ x = 1-3*x^4/20 := by
  have hD : 0 < r₁^2-r₀^2 := by nlinarith
  have hX : x^2 ≤ r₀^2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  simp [flankReferenceProfile,Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hX) hD.le)]

theorem flankReferenceProfile_on_tail {r₀ r₁ x : ℝ} (h₀ : 0 ≤ r₀)
    (h₁ : r₀ < r₁) (hx : r₁ ≤ |x|) : flankReferenceProfile r₀ r₁ x = 17/20 := by
  have hD : 0 < r₁^2-r₀^2 := by nlinarith
  have hX : r₁^2 ≤ x^2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (h₀.trans h₁.le) hx 2
  have hη : 1 ≤ (x^2-r₀^2)/(r₁^2-r₀^2) := (le_div_iff₀ hD).mpr (by linarith)
  simp [flankReferenceProfile,Real.smoothTransition.one_of_one_le hη]

theorem flankReferenceProfile_bounds {r₀ r₁ : ℝ} (h₀ : 0 ≤ r₀) (h₁ : r₀ < r₁)
    (hR : 0 < 1-3*r₁^4/20) (x : ℝ) :
    0 < min (1-3*r₁^4/20) (17/20) ∧
      min (1-3*r₁^4/20) (17/20) ≤ flankReferenceProfile r₀ r₁ x ∧
      flankReferenceProfile r₀ r₁ x ≤ 1 := by
  refine ⟨lt_min hR (by norm_num),?_⟩
  rcases le_or_gt r₁ |x| with hx|hx
  · rw [flankReferenceProfile_on_tail h₀ h₁ hx]
    exact ⟨min_le_right _ _,by norm_num⟩
  · let η := Real.smoothTransition ((x^2-r₀^2)/(r₁^2-r₀^2))
    have hη : 0 ≤ η := Real.smoothTransition.nonneg _
    have hη₁ : η ≤ 1 := Real.smoothTransition.le_one _
    have hη' : 0 ≤ 1-η := sub_nonneg.mpr hη₁
    have H : x^4 ≤ r₁^4 := by
      have H := pow_le_pow_left₀ (abs_nonneg x) hx.le 4
      have hx4 : |x|^4 = x^4 := by
        rw [show |x|^4 = (|x|^2)^2 by ring,sq_abs]
        ring
      simpa only [hx4] using H
    let m := min (1-3*r₁^4/20) (17/20)
    have hL : m ≤ 1-3*x^4/20 := (min_le_left _ _).trans (by linarith)
    have hT : m ≤ (17/20 : ℝ) := min_le_right _ _
    have hm := add_le_add (mul_le_mul_of_nonneg_left hL hη')
      (mul_le_mul_of_nonneg_left hT hη)
    have hM := add_le_add
      (mul_le_mul_of_nonneg_left (show 1-3*x^4/20 ≤ (1 : ℝ) by nlinarith [sq_nonneg (x^2)]) hη')
      (mul_le_mul_of_nonneg_left (show (17/20 : ℝ) ≤ 1 by norm_num) hη)
    change m ≤ (1-η)*(1-3*x^4/20)+η*(17/20) ∧
      (1-η)*(1-3*x^4/20)+η*(17/20) ≤ 1
    constructor <;> linarith only [hm,hM]


end KS.Stability