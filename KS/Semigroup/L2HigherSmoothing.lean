module

public import KS.Semigroup.H2LinearSmoothing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Positive-time first and third derivative bounds on all of L² -/

@[expose] public section
noncomputable section
open MeasureTheory Filter SchwartzMap LineDeriv
open scoped NNReal ENNReal

namespace KS

theorem norm_derivativeFrequencyMultiplier_le_quartic (η : ℝ) (t : ℝ≥0)
    (ht : 0 < t) (ω : ℝ) :
    ‖derivativeFrequencyMultiplier η t ω‖ ≤
      2 * Real.exp ((1 / 2 - η) * (t : ℝ)) * (t : ℝ) ^ (-(1 / 4 : ℝ)) := by
  let ξ : ℝ := 2 * Real.pi * ω
  have ht' : (0 : ℝ) < t := ht
  have hquartic : ξ ^ 2 * Real.exp (-(t : ℝ) * ξ ^ 4) ≤
      2 * (4 * (t : ℝ)) ^ (-(1 / 2 : ℝ)) := by
    have h := quartic_second_factor_le (4 * (t : ℝ)) ξ (by positivity)
    rw [show -(4 * (t : ℝ)) * ξ ^ 4 / 4 = -(t : ℝ) * ξ ^ 4 by ring] at h
    exact h
  have hrpow : (4 * (t : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ (t : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos ht' (by linarith only [ht']) (by norm_num)
  have hweight : quarticWeight1 t ω ≤ 4 * (t : ℝ) ^ (-(1 / 2 : ℝ)) :=
    hquartic.trans ((mul_le_mul_of_nonneg_left hrpow (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg t.property _)))
  have hsquare : ((t : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = (t : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [pow_two, ← Real.rpow_add ht']
    norm_num
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  calc
    ‖derivativeFrequencyMultiplier η t ω‖ ^ 2 ≤
        Real.exp ((1 / 2 - η) * (t : ℝ)) ^ 2 * quarticWeight1 t ω :=
      norm_derivativeFrequencyMultiplier_sq_le_quartic η t ω
    _ ≤ Real.exp ((1 / 2 - η) * (t : ℝ)) ^ 2 * (4 * (t : ℝ) ^ (-(1 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_left hweight (sq_nonneg _)
    _ = (2 * Real.exp ((1 / 2 - η) * (t : ℝ)) * (t : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 := by
      rw [mul_pow, mul_pow, hsquare]
      ring

theorem norm_evolutionD1_apply_le (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L2) :
    ‖evolutionD1 η t ht f‖ ≤
      2 * Real.exp ((1 / 2 - η) * (t : ℝ)) * (t : ℝ) ^ (-(1 / 4 : ℝ)) * ‖f‖ :=
  norm_boundedFourierMultiplier_apply_le _ _ _ (norm_derivativeFrequencyMultiplier_le_quartic η t ht) f

theorem norm_evolutionD1_le (η : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    ‖evolutionD1 η t ht‖ ≤
      2 * Real.exp ((1 / 2 - η) * (t : ℝ)) * (t : ℝ) ^ (-(1 / 4 : ℝ)) :=
  (evolutionD1 η t ht).opNorm_le_bound (by positivity) (norm_evolutionD1_apply_le η t ht)

theorem norm_evolutionD2_le (η : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    ‖evolutionD2 η t ht‖ ≤
      2 * Real.exp ((1 / 2 - η) * (t : ℝ)) * (t : ℝ) ^ (-(1 / 2 : ℝ)) :=
  (evolutionD2 η t ht).opNorm_le_bound (by positivity) (norm_evolutionD2_apply_le η t ht)

theorem norm_thirdFrequencyMultiplier_le_quartic (η : ℝ) (t : ℝ≥0)
    (ht : 0 < t) (ω : ℝ) :
    ‖thirdFrequencyMultiplier η t ω‖ ≤
      8 * Real.exp ((1 / 2 - η) * (t : ℝ)) * (t : ℝ) ^ (-(3 / 4 : ℝ)) := by
  rw [thirdFrequencyMultiplier_eq_half, norm_mul]
  refine (mul_le_mul (norm_secondHalfMultiplier_le η t ht ω)
    (norm_derivativeFrequencyMultiplier_le_quartic η (t / 2) (half_pos ht) ω)
    (norm_nonneg _) (by positivity)).trans ?_
  simpa only [NNReal.coe_div, NNReal.coe_ofNat, show (4 : ℝ) * 2 = 8 by norm_num,
    show (1 / 2 + 1 / 4 : ℝ) = 3 / 4 by norm_num] using
    halfTime_smoothing_bound 2 (1 / 2 - η) (t : ℝ) (1 / 4) (by norm_num) ht (by norm_num)

theorem thirdFrequencyMultiplier_memLp_top (η : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    MemLp (thirdFrequencyMultiplier η t) ∞ volume :=
  memLp_top_of_bound (continuous_thirdFrequencyMultiplier η t).aestronglyMeasurable _
    (Eventually.of_forall (norm_thirdFrequencyMultiplier_le_quartic η t ht))

def evolutionD3 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) : L2 →L[ℂ] L2 :=
  boundedFourierMultiplier (thirdFrequencyMultiplier η t) (thirdFrequencyMultiplier_memLp_top η t ht)

theorem coeFn_fourierL2_evolutionD3 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L2) :
    fourierL2 (evolutionD3 η t ht f) =ᵐ[volume] fun ω =>
      thirdFrequencyMultiplier η t ω * fourierL2 f ω :=
  coeFn_fourierL2_boundedFourierMultiplier _ _ f

theorem norm_evolutionD3_apply_le (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L2) :
    ‖evolutionD3 η t ht f‖ ≤
      8 * Real.exp ((1 / 2 - η) * (t : ℝ)) * (t : ℝ) ^ (-(3 / 4 : ℝ)) * ‖f‖ :=
  norm_boundedFourierMultiplier_apply_le _ _ _ (norm_thirdFrequencyMultiplier_le_quartic η t ht) f

theorem norm_evolutionD3_le (η : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    ‖evolutionD3 η t ht‖ ≤
      8 * Real.exp ((1 / 2 - η) * (t : ℝ)) * (t : ℝ) ^ (-(3 / 4 : ℝ)) :=
  (evolutionD3 η t ht).opNorm_le_bound (by positivity) (norm_evolutionD3_apply_le η t ht)

theorem distribution_derivative_evolutionD2 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L2) :
    ∂_{(1 : ℝ)} (evolutionD2 η t ht f : 𝓢'(ℝ, ℂ)) = (evolutionD3 η t ht f : 𝓢'(ℝ, ℂ)) := by
  simpa only [LinearIsometryEquiv.symm_apply_apply] using
    (distribution_derivative_fourierL2_symm (fourierL2 (evolutionD2 η t ht f))
      (fourierL2 (evolutionD3 η t ht f)) (by
        filter_upwards [coeFn_fourierL2_evolutionD2 η t ht f, coeFn_fourierL2_evolutionD3 η t ht f]
          with ω h₂ h₃
        simp only [h₂, h₃, thirdFrequencyMultiplier_eq_derivative, mul_assoc]))

theorem distribution_secondDerivative_evolutionD1 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L2) :
    ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (evolutionD1 η t ht f : 𝓢'(ℝ, ℂ))) =
      (evolutionD3 η t ht f : 𝓢'(ℝ, ℂ)) := by
  rw [distribution_derivative_evolutionD1, distribution_derivative_evolutionD2]

end KS
