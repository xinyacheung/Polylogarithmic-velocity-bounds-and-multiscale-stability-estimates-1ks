module

public import KS.Semigroup.EndpointReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Operator-norm continuity of the first endpoint at strictly positive times -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace KS

abbrev PositiveTime := {t : ℝ≥0 // 0 < t}

theorem quarticWeight1_antitone (a t : ℝ≥0) (hat : a ≤ t) (ω : ℝ) :
    quarticWeight1 t ω ≤ quarticWeight1 a ω := by
  unfold quarticWeight1 quarticWeight0
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (show (a : ℝ) ≤ (t : ℝ) from hat)) (by positivity))) (sq_nonneg _)

theorem norm_derivativeFrequencyMultiplier_sq_le_on (η : ℝ) (a b t : ℝ≥0)
    (hat : a ≤ t) (htb : t ≤ b) (ω : ℝ) :
    ‖derivativeFrequencyMultiplier η t ω‖ ^ 2 ≤
      Real.exp (|1 / 2 - η| * (b : ℝ)) ^ 2 * quarticWeight1 a ω := by
  apply (norm_derivativeFrequencyMultiplier_sq_le_quartic η t ω).trans
  apply mul_le_mul _ (quarticWeight1_antitone a t hat ω) (quarticWeight1_nonneg t ω) (sq_nonneg _)
  exact pow_le_pow_left₀ (Real.exp_nonneg _) (Real.exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_right (le_abs_self _) t.property).trans
      (mul_le_mul_of_nonneg_left (show (t : ℝ) ≤ (b : ℝ) from htb) (abs_nonneg _)))) 2

theorem continuous_derivativeFrequencyMultiplier_time (η ω : ℝ) :
    Continuous (fun t : ℝ≥0 => derivativeFrequencyMultiplier η t ω) :=
  (continuous_frequencyMultiplier_time η ω).const_mul (((2 * Real.pi * ω : ℝ) : ℂ) * Complex.I)

def endpointDifferenceIntegrand (η : ℝ) (t₀ t : PositiveTime) (ω : ℝ) : ℝ :=
  ‖derivativeFrequencyMultiplier η t.val ω - derivativeFrequencyMultiplier η t₀.val ω‖ ^ 2

theorem continuous_endpointDifferenceIntegrand_time (η : ℝ) (t₀ : PositiveTime) (ω : ℝ) :
    Continuous (fun t => endpointDifferenceIntegrand η t₀ t ω) :=
  (((continuous_derivativeFrequencyMultiplier_time η ω).comp continuous_subtype_val).sub
    continuous_const).norm.pow 2

theorem aestronglyMeasurable_endpointDifferenceIntegrand (η : ℝ) (t₀ t : PositiveTime) :
    AEStronglyMeasurable (endpointDifferenceIntegrand η t₀ t) volume :=
  ((continuous_derivativeFrequencyMultiplier η t.val).sub
    (continuous_derivativeFrequencyMultiplier η t₀.val)).norm.aestronglyMeasurable.pow 2

theorem smoothingMultiplier1_sub_norm_sq (η : ℝ) (t₀ t : PositiveTime) :
    ‖smoothingMultiplier1 η t.val t.property - smoothingMultiplier1 η t₀.val t₀.property‖ ^ 2 =
      ∫ ω : ℝ, endpointDifferenceIntegrand η t₀ t ω := by
  rw [l2_norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (smoothingMultiplier1 η t.val t.property)
    (smoothingMultiplier1 η t₀.val t₀.property),
    coeFn_smoothingMultiplier1 η t.val t.property,
    coeFn_smoothingMultiplier1 η t₀.val t₀.property] with ω hs ht ht₀
  simp only [hs, Pi.sub_apply, ht, ht₀, endpointDifferenceIntegrand]

theorem norm_endpointDifferenceIntegrand_le (η : ℝ) (t₀ t : PositiveTime) (a b : ℝ≥0)
    (ha₀ : a ≤ t₀.val) (h₀b : t₀.val ≤ b) (hat : a ≤ t.val) (htb : t.val ≤ b) (ω : ℝ) :
    ‖endpointDifferenceIntegrand η t₀ t ω‖ ≤
      4 * Real.exp (|1 / 2 - η| * (b : ℝ)) ^ 2 * quarticWeight1 a ω := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _)
    (norm_sub_le (derivativeFrequencyMultiplier η t.val ω)
      (derivativeFrequencyMultiplier η t₀.val ω)) 2
  simp only [endpointDifferenceIntegrand, Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [norm_derivativeFrequencyMultiplier_sq_le_on η a b t.val hat htb ω,
    norm_derivativeFrequencyMultiplier_sq_le_on η a b t₀.val ha₀ h₀b ω,
    sq_nonneg (‖derivativeFrequencyMultiplier η t.val ω‖ -
      ‖derivativeFrequencyMultiplier η t₀.val ω‖)]

theorem continuousAt_integral_endpointDifferenceIntegrand (η : ℝ) (t₀ : PositiveTime) :
    ContinuousAt (fun t => ∫ ω : ℝ, endpointDifferenceIntegrand η t₀ t ω) t₀ := by
  apply continuousAt_of_dominated
    (bound := fun ω => 4 * Real.exp (|1 / 2 - η| * ((t₀.val + 1 : ℝ≥0) : ℝ)) ^ 2 *
      quarticWeight1 (t₀.val / 2) ω)
    (Eventually.of_forall (aestronglyMeasurable_endpointDifferenceIntegrand η t₀)) ?_
    ((integrable_quarticWeight1 (t₀.val / 2) (half_pos t₀.property)).const_mul _)
    (Eventually.of_forall fun ω => (continuous_endpointDifferenceIntegrand_time η t₀ ω).continuousAt)
  filter_upwards [(continuous_subtype_val.tendsto t₀).eventually
    (eventually_gt_nhds (half_lt_self t₀.property)),
    (continuous_subtype_val.tendsto t₀).eventually
      (eventually_lt_nhds (lt_add_of_pos_right t₀.val zero_lt_one))] with t hlo hhi
  exact Eventually.of_forall (norm_endpointDifferenceIntegrand_le η t₀ t _ _
    (half_le_self zero_le) (le_add_of_nonneg_right zero_le_one) hlo.le hhi.le)

theorem continuous_smoothingMultiplier1 (η : ℝ) :
    Continuous (fun t : PositiveTime => smoothingMultiplier1 η t.val t.property) := by
  apply continuous_iff_continuousAt.mpr
  intro t₀
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [← smoothingMultiplier1_sub_norm_sq, Real.sqrt_sq (norm_nonneg _),
    sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), Real.sqrt_zero] using
    Filter.Tendsto.sqrt (continuousAt_integral_endpointDifferenceIntegrand η t₀)

theorem fourierProductCLM_sub (q r : L2) :
    fourierProductCLM q - fourierProductCLM r = fourierProductCLM (q - r) := by
  apply ContinuousLinearMap.ext
  intro f
  change fourierProduct q f - fourierProduct r f = fourierProduct (q - r) f
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (fourierProduct q f) (fourierProduct r f),
    coeFn_fourierProduct q f, coeFn_fourierProduct r f,
    coeFn_fourierProduct (q - r) f, Lp.coeFn_sub q r] with ω hs hq hr hqr hsub
  simp only [hs, Pi.sub_apply, hq, hr, hqr, hsub, sub_mul]

theorem norm_fourierProductCLM_le (q : L2) : ‖fourierProductCLM q‖ ≤ ‖q‖ :=
  (fourierProductCLM q).opNorm_le_bound (norm_nonneg q) (norm_fourierProduct_le q)

theorem lipschitz_fourierProductCLM : LipschitzWith 1 fourierProductCLM := by
  apply LipschitzWith.of_dist_le_mul
  intro q r
  simpa only [dist_eq_norm, fourierProductCLM_sub, NNReal.coe_one, one_mul] using
    norm_fourierProductCLM_le (q - r)

theorem continuous_endpoint1 (η : ℝ) :
    Continuous (fun t : PositiveTime => endpoint1 η t.val t.property) :=
  continuous_const.clm_comp
    (lipschitz_fourierProductCLM.continuous.comp (continuous_smoothingMultiplier1 η))

theorem continuous_endpoint1_apply (η : ℝ) :
    Continuous (fun p : PositiveTime × L1 => endpoint1 η p.1.val p.1.property p.2) :=
  ((continuous_endpoint1 η).comp continuous_fst).clm_apply continuous_snd

def positiveTimeOfReal (r : {r : ℝ // 0 < r}) : PositiveTime :=
  ⟨⟨r.val, r.property.le⟩, r.property⟩

theorem continuous_positiveTimeOfReal : Continuous positiveTimeOfReal := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.subtype_mk _

theorem continuous_endpoint1_real (η : ℝ) :
    Continuous ((fun t : PositiveTime => endpoint1 η t.val t.property) ∘ positiveTimeOfReal) :=
  (continuous_endpoint1 η).comp continuous_positiveTimeOfReal

end KS
