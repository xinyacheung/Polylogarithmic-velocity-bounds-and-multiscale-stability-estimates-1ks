module

public import KS.Foundations.H2PhysicalNorm
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Angular-frequency normalization of the physical H² norm -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace KS

def angularFourierL2 (f : L2) (ξ : ℝ) : ℂ :=
  (physicalFrequencyScale ^ (-(1 / 2 : ℝ))) • fourierL2 f (ξ / physicalFrequencyScale)

def h2AngularIntegrand (U : H2) (ξ : ℝ) : ℝ :=
  (1 + ξ ^ 2) ^ 2 * ‖angularFourierL2 (h2ToL2 U) ξ‖ ^ 2

theorem angularNormalization_sq :
    (physicalFrequencyScale ^ (-(1 / 2 : ℝ))) ^ 2 = physicalFrequencyScale⁻¹ := by
  rw [← Real.rpow_mul_natCast physicalFrequencyScale_pos.le]
  norm_num [Real.rpow_neg_one]

theorem angularFrequency_weight (ξ : ℝ) :
    1 + physicalFrequencyScale ^ 2 * (ξ / physicalFrequencyScale) ^ 2 = 1 + ξ ^ 2 := by
  field_simp [physicalFrequencyScale_pos.ne']

theorem h2AngularIntegrand_eq_scaled (U : H2) (ξ : ℝ) :
    h2AngularIntegrand U ξ =
      physicalFrequencyScale⁻¹ * h2PhysicalIntegrand U (ξ / physicalFrequencyScale) := by
  simp only [h2AngularIntegrand, angularFourierL2, h2PhysicalIntegrand,
    norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg physicalFrequencyScale_pos.le _),
    mul_pow, angularNormalization_sq, angularFrequency_weight]
  ring

theorem integrable_h2AngularIntegrand (U : H2) : Integrable (h2AngularIntegrand U) volume := by
  have h := ((integrable_h2PhysicalIntegrand U).comp_mul_left'
    (inv_ne_zero physicalFrequencyScale_pos.ne')).const_mul physicalFrequencyScale⁻¹
  exact h.congr (Filter.Eventually.of_forall fun ξ => by
    simpa only [div_eq_mul_inv, mul_comm] using (h2AngularIntegrand_eq_scaled U ξ).symm)

theorem integral_h2AngularIntegrand (U : H2) :
    (∫ ξ : ℝ, h2AngularIntegrand U ξ) = h2N2 U ^ 2 := by
  simp_rw [h2AngularIntegrand_eq_scaled]
  rw [integral_const_mul, Measure.integral_comp_div, abs_of_pos physicalFrequencyScale_pos,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ physicalFrequencyScale_pos.ne', one_mul,
    ← h2N2_sq_eq_integral]

end KS
