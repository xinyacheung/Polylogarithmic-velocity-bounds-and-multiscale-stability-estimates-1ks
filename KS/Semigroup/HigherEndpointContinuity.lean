module

public import KS.Semigroup.HigherL1Endpoints
public import KS.Semigroup.EndpointContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Positive-time continuity of the higher L¹ endpoints -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace KS

theorem quarticWeight0_antitone (a t : ℝ≥0) (hat : a ≤ t) (ω : ℝ) :
    quarticWeight0 t ω ≤ quarticWeight0 a ω := by
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (show (a : ℝ) ≤ (t : ℝ) from hat)) (by positivity))

theorem exp_half_sq (γ t : ℝ) : Real.exp (γ * (t / 2)) ^ 2 = Real.exp (γ * t) := by
  rw [← Real.exp_nat_mul]
  exact congrArg Real.exp (by norm_num; ring)

theorem norm_secondHalfMultiplier_sq_le (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (ω : ℝ) :
    ‖secondHalfMultiplier η t ω‖ ^ 2 ≤
      4 * Real.exp ((1 / 2 - η) * (t : ℝ)) * (t : ℝ)⁻¹ := by
  have hb := pow_le_pow_left₀ (norm_nonneg _) (norm_secondHalfMultiplier_le η t ht ω) 2
  have hr : ((t : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (t : ℝ)⁻¹ := by
    norm_num [← Real.rpow_mul_natCast (x := (t : ℝ)) t.property, Real.rpow_neg_one]
  simpa only [mul_pow, hr, exp_half_sq, show (2 : ℝ) ^ 2 = 4 by norm_num] using hb

theorem norm_half_product_sq_le (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (ω : ℝ) (z : ℂ) (W : ℝ)
    (hz : ‖z‖ ^ 2 ≤ Real.exp ((1 / 2 - η) * ((t : ℝ) / 2)) ^ 2 * W) :
    ‖secondHalfMultiplier η t ω * z‖ ^ 2 ≤
      4 * (t : ℝ)⁻¹ * Real.exp ((1 / 2 - η) * (t : ℝ)) ^ 2 * W := by
  have h := mul_le_mul (norm_secondHalfMultiplier_sq_le η t ht ω) hz
    (sq_nonneg ‖z‖) (by positivity)
  rw [exp_half_sq] at h
  simpa only [norm_mul, mul_pow, pow_two, mul_assoc, mul_left_comm, mul_comm] using h

theorem norm_secondFrequencyMultiplier_sq_le_quartic (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (ω : ℝ) :
    ‖secondFrequencyMultiplier η t ω‖ ^ 2 ≤
      4 * (t : ℝ)⁻¹ * Real.exp ((1 / 2 - η) * (t : ℝ)) ^ 2 * quarticWeight0 (t / 2) ω := by
  rw [secondFrequencyMultiplier_eq_half]
  exact norm_half_product_sq_le η t ht ω _ _ (by
    simpa only [NNReal.coe_div, NNReal.coe_ofNat] using norm_frequencyMultiplier_sq_le_quartic η (t / 2) ω)

theorem norm_thirdFrequencyMultiplier_sq_le_quartic (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (ω : ℝ) :
    ‖thirdFrequencyMultiplier η t ω‖ ^ 2 ≤
      4 * (t : ℝ)⁻¹ * Real.exp ((1 / 2 - η) * (t : ℝ)) ^ 2 * quarticWeight1 (t / 2) ω := by
  rw [thirdFrequencyMultiplier_eq_half]
  exact norm_half_product_sq_le η t ht ω _ _ (by
    simpa only [NNReal.coe_div, NNReal.coe_ofNat] using norm_derivativeFrequencyMultiplier_sq_le_quartic η (t / 2) ω)

theorem higherSmoothingCoefficient_le_on (γ : ℝ) (a b t : ℝ≥0) (ha : 0 < a)
    (hat : a ≤ t) (htb : t ≤ b) :
    4 * (t : ℝ)⁻¹ * Real.exp (γ * (t : ℝ)) ^ 2 ≤
      4 * (a : ℝ)⁻¹ * Real.exp (|γ| * (b : ℝ)) ^ 2 := by
  have hi : (t : ℝ)⁻¹ ≤ (a : ℝ)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (show 0 < (a : ℝ) from ha)
      (show (a : ℝ) ≤ (t : ℝ) from hat)
  have he : Real.exp (γ * (t : ℝ)) ^ 2 ≤ Real.exp (|γ| * (b : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Real.exp_nonneg _) (Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_right (le_abs_self _) t.property).trans
        (mul_le_mul_of_nonneg_left (show (t : ℝ) ≤ (b : ℝ) from htb) (abs_nonneg _)))) 2
  exact mul_le_mul (mul_le_mul_of_nonneg_left hi (by norm_num)) he (sq_nonneg _) (by positivity)

theorem norm_secondFrequencyMultiplier_sq_le_on (η : ℝ) (a b t : ℝ≥0) (ha : 0 < a)
    (hat : a ≤ t) (htb : t ≤ b) (ω : ℝ) :
    ‖secondFrequencyMultiplier η t ω‖ ^ 2 ≤
      4 * (a : ℝ)⁻¹ * Real.exp (|1 / 2 - η| * (b : ℝ)) ^ 2 * quarticWeight0 (a / 2) ω := by
  apply (norm_secondFrequencyMultiplier_sq_le_quartic η t (ha.trans_le hat) ω).trans
  exact mul_le_mul (higherSmoothingCoefficient_le_on (1 / 2 - η) a b t ha hat htb)
    (quarticWeight0_antitone (a / 2) (t / 2) (div_le_div_of_nonneg_right hat (by norm_num)) ω)
    (quarticWeight0_nonneg _ _) (by positivity)

theorem norm_thirdFrequencyMultiplier_sq_le_on (η : ℝ) (a b t : ℝ≥0) (ha : 0 < a)
    (hat : a ≤ t) (htb : t ≤ b) (ω : ℝ) :
    ‖thirdFrequencyMultiplier η t ω‖ ^ 2 ≤
      4 * (a : ℝ)⁻¹ * Real.exp (|1 / 2 - η| * (b : ℝ)) ^ 2 * quarticWeight1 (a / 2) ω := by
  apply (norm_thirdFrequencyMultiplier_sq_le_quartic η t (ha.trans_le hat) ω).trans
  exact mul_le_mul (higherSmoothingCoefficient_le_on (1 / 2 - η) a b t ha hat htb)
    (quarticWeight1_antitone (a / 2) (t / 2) (div_le_div_of_nonneg_right hat (by norm_num)) ω)
    (quarticWeight1_nonneg _ _) (by positivity)

def endpoint2DifferenceIntegrand (η : ℝ) (t₀ t : PositiveTime) (ω : ℝ) : ℝ :=
  ‖secondFrequencyMultiplier η t.val ω - secondFrequencyMultiplier η t₀.val ω‖ ^ 2

def endpoint3DifferenceIntegrand (η : ℝ) (t₀ t : PositiveTime) (ω : ℝ) : ℝ :=
  ‖thirdFrequencyMultiplier η t.val ω - thirdFrequencyMultiplier η t₀.val ω‖ ^ 2

theorem continuous_endpoint2DifferenceIntegrand_time (η : ℝ) (t₀ : PositiveTime) (ω : ℝ) :
    Continuous (fun t => endpoint2DifferenceIntegrand η t₀ t ω) :=
  (((continuous_secondFrequencyMultiplier_time η ω).comp continuous_subtype_val).sub
    continuous_const).norm.pow 2

theorem continuous_endpoint3DifferenceIntegrand_time (η : ℝ) (t₀ : PositiveTime) (ω : ℝ) :
    Continuous (fun t => endpoint3DifferenceIntegrand η t₀ t ω) :=
  (((continuous_thirdFrequencyMultiplier_time η ω).comp continuous_subtype_val).sub
    continuous_const).norm.pow 2

theorem aestronglyMeasurable_endpoint2DifferenceIntegrand (η : ℝ) (t₀ t : PositiveTime) :
    AEStronglyMeasurable (endpoint2DifferenceIntegrand η t₀ t) volume :=
  ((continuous_secondFrequencyMultiplier η t.val).sub
    (continuous_secondFrequencyMultiplier η t₀.val)).norm.aestronglyMeasurable.pow 2

theorem aestronglyMeasurable_endpoint3DifferenceIntegrand (η : ℝ) (t₀ t : PositiveTime) :
    AEStronglyMeasurable (endpoint3DifferenceIntegrand η t₀ t) volume :=
  ((continuous_thirdFrequencyMultiplier η t.val).sub
    (continuous_thirdFrequencyMultiplier η t₀.val)).norm.aestronglyMeasurable.pow 2

theorem smoothingMultiplier2_sub_norm_sq (η : ℝ) (t₀ t : PositiveTime) :
    ‖smoothingMultiplier2 η t.val t.property - smoothingMultiplier2 η t₀.val t₀.property‖ ^ 2 =
      ∫ ω : ℝ, endpoint2DifferenceIntegrand η t₀ t ω := by
  rw [l2_norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (smoothingMultiplier2 η t.val t.property)
    (smoothingMultiplier2 η t₀.val t₀.property),
    coeFn_smoothingMultiplier2 η t.val t.property,
    coeFn_smoothingMultiplier2 η t₀.val t₀.property] with ω hs ht ht₀
  simp only [hs, Pi.sub_apply, ht, ht₀, endpoint2DifferenceIntegrand]

theorem smoothingMultiplier3_sub_norm_sq (η : ℝ) (t₀ t : PositiveTime) :
    ‖smoothingMultiplier3 η t.val t.property - smoothingMultiplier3 η t₀.val t₀.property‖ ^ 2 =
      ∫ ω : ℝ, endpoint3DifferenceIntegrand η t₀ t ω := by
  rw [l2_norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (smoothingMultiplier3 η t.val t.property)
    (smoothingMultiplier3 η t₀.val t₀.property),
    coeFn_smoothingMultiplier3 η t.val t.property,
    coeFn_smoothingMultiplier3 η t₀.val t₀.property] with ω hs ht ht₀
  simp only [hs, Pi.sub_apply, ht, ht₀, endpoint3DifferenceIntegrand]

theorem norm_endpoint2DifferenceIntegrand_le (η : ℝ) (t₀ t : PositiveTime) (a b : ℝ≥0)
    (ha : 0 < a) (ha₀ : a ≤ t₀.val) (h₀b : t₀.val ≤ b) (hat : a ≤ t.val) (htb : t.val ≤ b) (ω : ℝ) :
    ‖endpoint2DifferenceIntegrand η t₀ t ω‖ ≤
      16 * (a : ℝ)⁻¹ * Real.exp (|1 / 2 - η| * (b : ℝ)) ^ 2 * quarticWeight0 (a / 2) ω := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _)
    (norm_sub_le (secondFrequencyMultiplier η t.val ω) (secondFrequencyMultiplier η t₀.val ω)) 2
  simp only [endpoint2DifferenceIntegrand, Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [norm_secondFrequencyMultiplier_sq_le_on η a b t.val ha hat htb ω,
    norm_secondFrequencyMultiplier_sq_le_on η a b t₀.val ha ha₀ h₀b ω,
    sq_nonneg (‖secondFrequencyMultiplier η t.val ω‖ - ‖secondFrequencyMultiplier η t₀.val ω‖)]

theorem norm_endpoint3DifferenceIntegrand_le (η : ℝ) (t₀ t : PositiveTime) (a b : ℝ≥0)
    (ha : 0 < a) (ha₀ : a ≤ t₀.val) (h₀b : t₀.val ≤ b) (hat : a ≤ t.val) (htb : t.val ≤ b) (ω : ℝ) :
    ‖endpoint3DifferenceIntegrand η t₀ t ω‖ ≤
      16 * (a : ℝ)⁻¹ * Real.exp (|1 / 2 - η| * (b : ℝ)) ^ 2 * quarticWeight1 (a / 2) ω := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _)
    (norm_sub_le (thirdFrequencyMultiplier η t.val ω) (thirdFrequencyMultiplier η t₀.val ω)) 2
  simp only [endpoint3DifferenceIntegrand, Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [norm_thirdFrequencyMultiplier_sq_le_on η a b t.val ha hat htb ω,
    norm_thirdFrequencyMultiplier_sq_le_on η a b t₀.val ha ha₀ h₀b ω,
    sq_nonneg (‖thirdFrequencyMultiplier η t.val ω‖ - ‖thirdFrequencyMultiplier η t₀.val ω‖)]

theorem continuousAt_integral_endpoint2DifferenceIntegrand (η : ℝ) (t₀ : PositiveTime) :
    ContinuousAt (fun t => ∫ ω : ℝ, endpoint2DifferenceIntegrand η t₀ t ω) t₀ := by
  apply continuousAt_of_dominated
    (bound := fun ω => 16 * (((t₀.val / 2 : ℝ≥0) : ℝ))⁻¹ *
      Real.exp (|1 / 2 - η| * ((t₀.val + 1 : ℝ≥0) : ℝ)) ^ 2 *
      quarticWeight0 ((t₀.val / 2) / 2) ω)
    (Eventually.of_forall (aestronglyMeasurable_endpoint2DifferenceIntegrand η t₀)) ?_
    ((integrable_quarticWeight0 ((t₀.val / 2) / 2) (half_pos (half_pos t₀.property))).const_mul _)
    (Eventually.of_forall fun ω => (continuous_endpoint2DifferenceIntegrand_time η t₀ ω).continuousAt)
  filter_upwards [(continuous_subtype_val.tendsto t₀).eventually
    (eventually_gt_nhds (half_lt_self t₀.property)),
    (continuous_subtype_val.tendsto t₀).eventually
      (eventually_lt_nhds (lt_add_of_pos_right t₀.val zero_lt_one))] with t hlo hhi
  exact Eventually.of_forall (norm_endpoint2DifferenceIntegrand_le η t₀ t _ _
    (half_pos t₀.property) (half_le_self zero_le) (le_add_of_nonneg_right zero_le_one) hlo.le hhi.le)

theorem continuousAt_integral_endpoint3DifferenceIntegrand (η : ℝ) (t₀ : PositiveTime) :
    ContinuousAt (fun t => ∫ ω : ℝ, endpoint3DifferenceIntegrand η t₀ t ω) t₀ := by
  apply continuousAt_of_dominated
    (bound := fun ω => 16 * (((t₀.val / 2 : ℝ≥0) : ℝ))⁻¹ *
      Real.exp (|1 / 2 - η| * ((t₀.val + 1 : ℝ≥0) : ℝ)) ^ 2 *
      quarticWeight1 ((t₀.val / 2) / 2) ω)
    (Eventually.of_forall (aestronglyMeasurable_endpoint3DifferenceIntegrand η t₀)) ?_
    ((integrable_quarticWeight1 ((t₀.val / 2) / 2) (half_pos (half_pos t₀.property))).const_mul _)
    (Eventually.of_forall fun ω => (continuous_endpoint3DifferenceIntegrand_time η t₀ ω).continuousAt)
  filter_upwards [(continuous_subtype_val.tendsto t₀).eventually
    (eventually_gt_nhds (half_lt_self t₀.property)),
    (continuous_subtype_val.tendsto t₀).eventually
      (eventually_lt_nhds (lt_add_of_pos_right t₀.val zero_lt_one))] with t hlo hhi
  exact Eventually.of_forall (norm_endpoint3DifferenceIntegrand_le η t₀ t _ _
    (half_pos t₀.property) (half_le_self zero_le) (le_add_of_nonneg_right zero_le_one) hlo.le hhi.le)

theorem continuous_smoothingMultiplier2 (η : ℝ) :
    Continuous (fun t : PositiveTime => smoothingMultiplier2 η t.val t.property) := by
  apply continuous_iff_continuousAt.mpr
  intro t₀
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [← smoothingMultiplier2_sub_norm_sq, Real.sqrt_sq (norm_nonneg _),
    sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), Real.sqrt_zero] using
    Filter.Tendsto.sqrt (continuousAt_integral_endpoint2DifferenceIntegrand η t₀)

theorem continuous_smoothingMultiplier3 (η : ℝ) :
    Continuous (fun t : PositiveTime => smoothingMultiplier3 η t.val t.property) := by
  apply continuous_iff_continuousAt.mpr
  intro t₀
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [← smoothingMultiplier3_sub_norm_sq, Real.sqrt_sq (norm_nonneg _),
    sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), Real.sqrt_zero] using
    Filter.Tendsto.sqrt (continuousAt_integral_endpoint3DifferenceIntegrand η t₀)

theorem continuous_endpoint2 (η : ℝ) :
    Continuous (fun t : PositiveTime => endpoint2 η t.val t.property) :=
  continuous_const.clm_comp
    (lipschitz_fourierProductCLM.continuous.comp (continuous_smoothingMultiplier2 η))

theorem continuous_endpoint3 (η : ℝ) :
    Continuous (fun t : PositiveTime => endpoint3 η t.val t.property) :=
  continuous_const.clm_comp
    (lipschitz_fourierProductCLM.continuous.comp (continuous_smoothingMultiplier3 η))

theorem continuous_endpoint2_apply (η : ℝ) :
    Continuous (fun p : PositiveTime × L1 => endpoint2 η p.1.val p.1.property p.2) :=
  ((continuous_endpoint2 η).comp continuous_fst).clm_apply continuous_snd

theorem continuous_endpoint3_apply (η : ℝ) :
    Continuous (fun p : PositiveTime × L1 => endpoint3 η p.1.val p.1.property p.2) :=
  ((continuous_endpoint3 η).comp continuous_fst).clm_apply continuous_snd

end KS
