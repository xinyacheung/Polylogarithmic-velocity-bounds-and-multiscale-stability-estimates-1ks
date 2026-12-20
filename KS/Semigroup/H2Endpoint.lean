module

public import KS.Semigroup.HigherEndpointContinuity
public import KS.Foundations.H2PhysicalNorm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The actual first L¹ endpoint lifted into H² -/

@[expose] public section
noncomputable section
open MeasureTheory SchwartzMap LineDeriv
open scoped NNReal ENNReal Topology

namespace KS

def endpoint1H2 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) : L1 →L[ℂ] H2 :=
  (BesselPotentialSpace.toLpₗᵢ ℝ ℂ 2 2).symm.toLinearIsometry.toContinuousLinearMap ∘L
    (endpoint1 η t ht - (physicalFrequencyScale ^ 2)⁻¹ • endpoint3 η t ht)

theorem endpoint1H2_apply (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L1) :
    endpoint1H2 η t ht f = (BesselPotentialSpace.toLpₗᵢ ℝ ℂ 2 2).symm
      (endpoint1 η t ht f - (physicalFrequencyScale ^ 2)⁻¹ • endpoint3 η t ht f) := by
  rfl

theorem endpoint1H2_toLp (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L1) :
    (endpoint1H2 η t ht f).toLp =
      endpoint1 η t ht f - (physicalFrequencyScale ^ 2)⁻¹ • endpoint3 η t ht f := by
  rw [endpoint1H2_apply, ← BesselPotentialSpace.toLpₗᵢ_apply]
  exact (BesselPotentialSpace.toLpₗᵢ ℝ ℂ 2 2).apply_symm_apply _

theorem endpoint1H2_eq_lift (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L1) :
    endpoint1H2 η t ht f = liftH2 (endpoint1 η t ht f) (endpoint3 η t ht f)
      (endpoint1_distribution_secondDerivative η t ht f) := by
  apply BesselPotentialSpace.injective_toLp ℝ ℂ 2 2
  rw [endpoint1H2_toLp, liftH2_toLp]

theorem endpoint1H2_toDistr (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L1) :
    (endpoint1H2 η t ht f).toDistr = (endpoint1 η t ht f : 𝓢'(ℝ, ℂ)) := by
  rw [endpoint1H2_eq_lift, liftH2_toDistr]

theorem h2ToL2_endpoint1H2 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L1) :
    h2ToL2 (endpoint1H2 η t ht f) = endpoint1 η t ht f := by
  rw [endpoint1H2_eq_lift, h2ToL2_liftH2]

theorem h2D2_endpoint1H2 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L1) :
    h2D2 (endpoint1H2 η t ht f) = endpoint3 η t ht f := by
  rw [endpoint1H2_eq_lift, h2D2_liftH2]

theorem h2D1_endpoint1H2 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L1) :
    h2D1 (endpoint1H2 η t ht f) = endpoint2 η t ht f := by
  apply l2_toDistribution_injective
  simpa only [h2D1_toDistribution, h2ToL2_endpoint1H2] using
    endpoint1_distribution_derivative η t ht f

theorem norm_endpoint1H2_apply (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L1) :
    ‖endpoint1H2 η t ht f‖ =
      ‖endpoint1 η t ht f - (physicalFrequencyScale ^ 2)⁻¹ • endpoint3 η t ht f‖ := by
  rw [← BesselPotentialSpace.norm_toLp_eq, endpoint1H2_toLp]

theorem h2N2_endpoint1H2 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L1) :
    h2N2 (endpoint1H2 η t ht f) = ‖endpoint1 η t ht f - endpoint3 η t ht f‖ := by
  rw [endpoint1H2_eq_lift, h2N2_liftH2]

theorem h2N2_endpoint1H2_sq (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L1) :
    h2N2 (endpoint1H2 η t ht f) ^ 2 =
      ‖endpoint1 η t ht f‖ ^ 2 + 2 * ‖endpoint2 η t ht f‖ ^ 2 + ‖endpoint3 η t ht f‖ ^ 2 := by
  rw [h2N2_sq_eq_derivative_norms, h2ToL2_endpoint1H2, h2D1_endpoint1H2, h2D2_endpoint1H2]

theorem h2N2_endpoint1H2_le (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L1) :
    h2N2 (endpoint1H2 η t ht f) ≤ Real.exp ((1 / 2 - η) * (t : ℝ)) *
      (smoothingConstant1 * (t : ℝ) ^ (-(3 / 8 : ℝ)) +
        smoothingConstant3 * (t : ℝ) ^ (-(7 / 8 : ℝ))) * ‖f‖ := by
  rw [h2N2_endpoint1H2]
  have h := (norm_sub_le (endpoint1 η t ht f) (endpoint3 η t ht f)).trans
    (add_le_add (norm_endpoint1_apply_le η t ht f) (norm_endpoint3_apply_le η t ht f))
  simpa only [mul_add, add_mul, mul_assoc, mul_left_comm, mul_comm] using h

theorem norm_endpoint1H2_apply_le (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L1) :
    ‖endpoint1H2 η t ht f‖ ≤ Real.exp ((1 / 2 - η) * (t : ℝ)) *
      (smoothingConstant1 * (t : ℝ) ^ (-(3 / 8 : ℝ)) +
        smoothingConstant3 * (t : ℝ) ^ (-(7 / 8 : ℝ))) * ‖f‖ :=
  (norm_le_h2N2 _).trans (h2N2_endpoint1H2_le η t ht f)

theorem norm_endpoint1H2_le (η : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    ‖endpoint1H2 η t ht‖ ≤ Real.exp ((1 / 2 - η) * (t : ℝ)) *
      (smoothingConstant1 * (t : ℝ) ^ (-(3 / 8 : ℝ)) +
        smoothingConstant3 * (t : ℝ) ^ (-(7 / 8 : ℝ))) := by
  apply (endpoint1H2 η t ht).opNorm_le_bound
    (mul_nonneg (Real.exp_nonneg _)
      (add_nonneg (mul_nonneg smoothingConstant1_pos.le (Real.rpow_nonneg t.property _))
        (mul_nonneg smoothingConstant3_pos.le (Real.rpow_nonneg t.property _))))
  exact norm_endpoint1H2_apply_le η t ht

theorem continuous_endpoint1H2 (η : ℝ) :
    Continuous (fun t : PositiveTime => endpoint1H2 η t.val t.property) :=
  continuous_const.clm_comp
    ((continuous_endpoint1 η).sub ((continuous_endpoint3 η).const_smul ((physicalFrequencyScale ^ 2)⁻¹)))

theorem continuous_endpoint1H2_apply (η : ℝ) :
    Continuous (fun p : PositiveTime × L1 => endpoint1H2 η p.1.val p.1.property p.2) :=
  ((continuous_endpoint1H2 η).comp continuous_fst).clm_apply continuous_snd

theorem continuous_endpoint1H2_real (η : ℝ) :
    Continuous ((fun t : PositiveTime => endpoint1H2 η t.val t.property) ∘ positiveTimeOfReal) :=
  (continuous_endpoint1H2 η).comp continuous_positiveTimeOfReal

end KS
