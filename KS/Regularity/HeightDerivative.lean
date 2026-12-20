module

public import KS.MildSolutions.HeightDuhamel
public import KS.MildSolutions.DuhamelIntegral
public import KS.Foundations.SchwartzTesting

/-! # The spatial derivative of the zero-order Duhamel integral -/

@[expose] public section
noncomputable section
open MeasureTheory SchwartzMap LineDeriv
open scoped NNReal

namespace KS

theorem heightDuhamelLagIntegrand_test (T : ℝ≥0) (u : Trajectory T) (t : TimeInterval T)
    (r : ℝ) (ψ : Schwartz) :
    schwartzTestL2 ψ (duhamelLagIntegrand 0 T u u t r) =
      -schwartzTestL2 (schwartzDerivative 1 ψ) (heightDuhamelLagIntegrand T u t r) := by
  by_cases hrt : r ≤ (t : ℝ)
  · rw [duhamelLagIntegrand_of_le 0 T u u t r hrt, heightDuhamelLagIntegrand_of_le T u t r hrt]
    by_cases hr : 0 < r
    · rw [duhamelLagBase_of_pos 0 T u u t r hr, heightDuhamelLagBase_of_pos T u t r hr]
      let lag := positiveTimeOfReal ⟨r, hr⟩
      let f := trajectoryExtend T u ((t : ℝ) - r)
      simpa only [duhamelPositiveLag, heightDuhamelPositiveLag, zero_mul, Real.exp_zero, one_smul,
        schwartzTestL2_apply] using
        endpoint_derivative_test_integral 0 lag.val lag.property (productL1 f f) ψ
    · simp only [duhamelLagBase_of_nonpos 0 T u u t r (le_of_not_gt hr),
        heightDuhamelLagBase_of_nonpos T u t r (le_of_not_gt hr), map_zero, neg_zero]
  · have htr := lt_of_not_ge hrt
    simp only [duhamelLagIntegrand_of_lt 0 T u u t r htr,
      heightDuhamelLagIntegrand_of_lt T u t r htr, map_zero, neg_zero]

/-- The derivative of the height integral is exactly the original unweighted slope integral. -/
theorem distribution_derivative_heightDuhamelValue (T : ℝ≥0) (u : Trajectory T)
    (t : TimeInterval T) :
    ∂_{(1 : ℝ)} (heightDuhamelValue T u t : 𝓢'(ℝ, ℂ)) = (duhamelValue 0 T u u t : 𝓢'(ℝ, ℂ)) := by
  ext ψ
  rw [distribution_derivative_apply, ← schwartzTestL2_apply (schwartzDerivative 1 ψ),
    ← schwartzTestL2_apply_distribution ψ, heightDuhamelValue, duhamelValue,
    ← (schwartzTestL2 (schwartzDerivative 1 ψ)).intervalIntegral_comp_comm
      (intervalIntegrable_heightDuhamelLagIntegrand T u t),
    ← (schwartzTestL2 ψ).intervalIntegral_comp_comm (intervalIntegrable_duhamelLagIntegrand 0 T u u t),
    ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun r _ => (heightDuhamelLagIntegrand_test T u t r ψ).symm

end KS
