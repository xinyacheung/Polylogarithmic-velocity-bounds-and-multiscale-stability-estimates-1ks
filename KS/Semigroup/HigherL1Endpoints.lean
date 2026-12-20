module

public import KS.Semigroup.HigherSmoothingBounds
public import KS.Semigroup.L1Endpoints

/-! # Actual second and third L¹ endpoints and their distribution derivatives -/

@[expose] public section
noncomputable section
open MeasureTheory SchwartzMap Filter LineDeriv
open scoped NNReal ENNReal

namespace KS

def endpoint2 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) : L1 →L[ℂ] L2 :=
  fourierL2.symm.toLinearIsometry.toContinuousLinearMap ∘L
    fourierProductCLM (smoothingMultiplier2 η t ht)

def endpoint3 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) : L1 →L[ℂ] L2 :=
  fourierL2.symm.toLinearIsometry.toContinuousLinearMap ∘L
    fourierProductCLM (smoothingMultiplier3 η t ht)

theorem endpoint2_apply (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L1) :
    endpoint2 η t ht f = fourierL2.symm (fourierProduct (smoothingMultiplier2 η t ht) f) := rfl

theorem endpoint3_apply (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L1) :
    endpoint3 η t ht f = fourierL2.symm (fourierProduct (smoothingMultiplier3 η t ht) f) := rfl

theorem fourierL2_endpoint2 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L1) :
    fourierL2 (endpoint2 η t ht f) = fourierProduct (smoothingMultiplier2 η t ht) f :=
  fourierL2.apply_symm_apply _

theorem fourierL2_endpoint3 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L1) :
    fourierL2 (endpoint3 η t ht f) = fourierProduct (smoothingMultiplier3 η t ht) f :=
  fourierL2.apply_symm_apply _

theorem coeFn_fourierL2_endpoint2 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L1) :
    fourierL2 (endpoint2 η t ht f) =ᵐ[volume]
      fun ω => secondFrequencyMultiplier η t ω * fourierL1 f ω := by
  rw [fourierL2_endpoint2]
  exact (coeFn_fourierProduct _ f).trans
    ((coeFn_smoothingMultiplier2 η t ht).mono (fun ω hω => congrArg (· * fourierL1 f ω) hω))

theorem coeFn_fourierL2_endpoint3 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L1) :
    fourierL2 (endpoint3 η t ht f) =ᵐ[volume]
      fun ω => thirdFrequencyMultiplier η t ω * fourierL1 f ω := by
  rw [fourierL2_endpoint3]
  exact (coeFn_fourierProduct _ f).trans
    ((coeFn_smoothingMultiplier3 η t ht).mono (fun ω hω => congrArg (· * fourierL1 f ω) hω))

theorem norm_endpoint2_apply_le (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L1) :
    ‖endpoint2 η t ht f‖ ≤ smoothingConstant2 *
      Real.exp ((1 / 2 - η) * (t : ℝ)) * (t : ℝ) ^ (-(5 / 8 : ℝ)) * ‖f‖ := by
  rw [endpoint2_apply, LinearIsometryEquiv.norm_map]
  exact (norm_fourierProduct_le _ f).trans
    (mul_le_mul_of_nonneg_right (norm_smoothingMultiplier2_le η t ht) (norm_nonneg f))

theorem norm_endpoint3_apply_le (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L1) :
    ‖endpoint3 η t ht f‖ ≤ smoothingConstant3 *
      Real.exp ((1 / 2 - η) * (t : ℝ)) * (t : ℝ) ^ (-(7 / 8 : ℝ)) * ‖f‖ := by
  rw [endpoint3_apply, LinearIsometryEquiv.norm_map]
  exact (norm_fourierProduct_le _ f).trans
    (mul_le_mul_of_nonneg_right (norm_smoothingMultiplier3_le η t ht) (norm_nonneg f))

theorem norm_endpoint2_le (η : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    ‖endpoint2 η t ht‖ ≤ smoothingConstant2 *
      Real.exp ((1 / 2 - η) * (t : ℝ)) * (t : ℝ) ^ (-(5 / 8 : ℝ)) :=
  (endpoint2 η t ht).opNorm_le_bound
    (mul_nonneg (mul_nonneg smoothingConstant2_pos.le (Real.exp_nonneg _))
      (Real.rpow_nonneg (x := (t : ℝ)) t.property _))
    (norm_endpoint2_apply_le η t ht)

theorem norm_endpoint3_le (η : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    ‖endpoint3 η t ht‖ ≤ smoothingConstant3 *
      Real.exp ((1 / 2 - η) * (t : ℝ)) * (t : ℝ) ^ (-(7 / 8 : ℝ)) :=
  (endpoint3 η t ht).opNorm_le_bound
    (mul_nonneg (mul_nonneg smoothingConstant3_pos.le (Real.exp_nonneg _))
      (Real.rpow_nonneg (x := (t : ℝ)) t.property _))
    (norm_endpoint3_apply_le η t ht)

theorem endpoint1_distribution_derivative (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L1) :
    ∂_{(1 : ℝ)} (endpoint1 η t ht f : 𝓢'(ℝ, ℂ)) =
      (endpoint2 η t ht f : 𝓢'(ℝ, ℂ)) := by
  rw [endpoint1_apply, endpoint2_apply]
  apply distribution_derivative_fourierL2_symm
  filter_upwards [coeFn_fourierProduct (smoothingMultiplier1 η t ht) f,
    coeFn_fourierProduct (smoothingMultiplier2 η t ht) f,
    coeFn_smoothingMultiplier1 η t ht, coeFn_smoothingMultiplier2 η t ht]
    with ω h1 h2 hq1 hq2
  simp only [h1, h2, hq1, hq2, secondFrequencyMultiplier_eq_derivative, mul_assoc]

theorem endpoint2_distribution_derivative (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L1) :
    ∂_{(1 : ℝ)} (endpoint2 η t ht f : 𝓢'(ℝ, ℂ)) =
      (endpoint3 η t ht f : 𝓢'(ℝ, ℂ)) := by
  rw [endpoint2_apply, endpoint3_apply]
  apply distribution_derivative_fourierL2_symm
  filter_upwards [coeFn_fourierProduct (smoothingMultiplier2 η t ht) f,
    coeFn_fourierProduct (smoothingMultiplier3 η t ht) f,
    coeFn_smoothingMultiplier2 η t ht, coeFn_smoothingMultiplier3 η t ht]
    with ω h2 h3 hq2 hq3
  simp only [h2, h3, hq2, hq3, thirdFrequencyMultiplier_eq_derivative, mul_assoc]

theorem endpoint1_distribution_secondDerivative (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L1) :
    ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (endpoint1 η t ht f : 𝓢'(ℝ, ℂ))) =
      (endpoint3 η t ht f : 𝓢'(ℝ, ℂ)) := by
  rw [endpoint1_distribution_derivative, endpoint2_distribution_derivative]

end KS
