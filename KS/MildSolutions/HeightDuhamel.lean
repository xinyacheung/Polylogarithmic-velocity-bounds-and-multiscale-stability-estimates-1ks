module

public import KS.MildSolutions.HeightKernel
public import KS.Foundations.Trajectory
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The zero-order Duhamel integral of a squared L² trajectory

The substitution \(r=t-s\) gives a fixed integration interval after cutting off
at \(r=t\). The auxiliary integrand is zero at nonpositive lag.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped NNReal Topology
attribute [local instance] Classical.propDecidable

namespace KS

def heightDuhamelPositiveLag (T : ℝ≥0) (u : Trajectory T) (t : TimeInterval T)
    (r : {r : ℝ // 0 < r}) : L2 :=
  endpoint0 0 (positiveTimeOfReal r).val (positiveTimeOfReal r).property
    (productL1 (trajectoryExtend T u ((t : ℝ) - r.val))
      (trajectoryExtend T u ((t : ℝ) - r.val)))

def heightDuhamelLagBase (T : ℝ≥0) (u : Trajectory T) (t : TimeInterval T) (r : ℝ) : L2 :=
  if hr : 0 < r then heightDuhamelPositiveLag T u t ⟨r, hr⟩ else 0

def heightDuhamelLagIntegrand (T : ℝ≥0) (u : Trajectory T) (t : TimeInterval T) : ℝ → L2 :=
  (Set.Iic (t : ℝ)).indicator (heightDuhamelLagBase T u t)

theorem continuous_heightDuhamelPositiveLag (T : ℝ≥0) (u : Trajectory T) (t : TimeInterval T) :
    Continuous (heightDuhamelPositiveLag T u t) := by
  have hinput : Continuous (fun r : {r : ℝ // 0 < r} => trajectoryExtend T u ((t : ℝ) - r.val)) :=
    (continuous_trajectoryExtend T u).comp (continuous_const.sub continuous_subtype_val)
  have hproduct : Continuous (fun r : {r : ℝ // 0 < r} =>
      productL1 (trajectoryExtend T u ((t : ℝ) - r.val)) (trajectoryExtend T u ((t : ℝ) - r.val))) :=
    (productL1.continuous.comp hinput).clm_apply hinput
  have hargs := continuous_id.prodMk hproduct
  unfold heightDuhamelPositiveLag
  simpa only [Function.comp_def, id_eq] using continuous_endpoint0_zero_real_apply.comp hargs

theorem stronglyMeasurable_heightDuhamelLagBase (T : ℝ≥0) (u : Trajectory T) (t : TimeInterval T) :
    StronglyMeasurable (heightDuhamelLagBase T u t) :=
  (continuous_heightDuhamelPositiveLag T u t).stronglyMeasurable.dite
    stronglyMeasurable_const measurableSet_Ioi

theorem stronglyMeasurable_heightDuhamelLagIntegrand (T : ℝ≥0) (u : Trajectory T)
    (t : TimeInterval T) : StronglyMeasurable (heightDuhamelLagIntegrand T u t) :=
  (stronglyMeasurable_heightDuhamelLagBase T u t).indicator measurableSet_Iic

theorem heightDuhamelLagBase_of_pos (T : ℝ≥0) (u : Trajectory T) (t : TimeInterval T)
    (r : ℝ) (hr : 0 < r) :
    heightDuhamelLagBase T u t r = heightDuhamelPositiveLag T u t ⟨r, hr⟩ := dite_eq_left hr

theorem heightDuhamelLagBase_of_nonpos (T : ℝ≥0) (u : Trajectory T) (t : TimeInterval T)
    (r : ℝ) (hr : r ≤ 0) : heightDuhamelLagBase T u t r = 0 := dite_eq_right (not_lt.mpr hr)

theorem heightDuhamelLagIntegrand_of_le (T : ℝ≥0) (u : Trajectory T) (t : TimeInterval T)
    (r : ℝ) (hrt : r ≤ (t : ℝ)) :
    heightDuhamelLagIntegrand T u t r = heightDuhamelLagBase T u t r :=
  Set.indicator_of_mem (s := Set.Iic (t : ℝ)) hrt _

theorem heightDuhamelLagIntegrand_of_lt (T : ℝ≥0) (u : Trajectory T) (t : TimeInterval T)
    (r : ℝ) (htr : (t : ℝ) < r) : heightDuhamelLagIntegrand T u t r = 0 :=
  Set.indicator_of_notMem (s := Set.Iic (t : ℝ)) (not_le.mpr htr) _

def heightDuhamelMajorant (T : ℝ≥0) (u : Trajectory T) (r : ℝ) : ℝ :=
  smoothingConstant0 * Real.exp ((1 / 2 : ℝ) * (T : ℝ)) * ‖u‖ ^ 2 * r ^ (-(1 / 8 : ℝ))

theorem norm_heightDuhamelPositiveLag_le (T : ℝ≥0) (u : Trajectory T)
    (t : TimeInterval T) (r : {r : ℝ // 0 < r}) (hrt : r.val ≤ (t : ℝ)) :
    ‖heightDuhamelPositiveLag T u t r‖ ≤ heightDuhamelMajorant T u r.val := by
  let f := trajectoryExtend T u ((t : ℝ) - r.val)
  have hf : ‖f‖ ≤ ‖u‖ := norm_trajectoryExtend_le T u _
  have hprod : ‖productL1 f f‖ ≤ ‖u‖ ^ 2 := by
    rw [pow_two]
    exact (norm_productL1_le f f).trans (mul_le_mul hf hf (norm_nonneg f) (norm_nonneg u))
  have hexp : Real.exp ((1 / 2 : ℝ) * r.val) ≤ Real.exp ((1 / 2 : ℝ) * (T : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hrt.trans t.property.2) (by norm_num))
  have hpow := Real.rpow_nonneg r.property.le (-(1 / 8 : ℝ))
  calc
    ‖heightDuhamelPositiveLag T u t r‖ ≤ smoothingConstant0 * Real.exp ((1 / 2 : ℝ) * r.val) *
        r.val ^ (-(1 / 8 : ℝ)) * ‖productL1 f f‖ := by
      change ‖endpoint0 0 (positiveTimeOfReal r).val (positiveTimeOfReal r).property
        (productL1 f f)‖ ≤ _
      simpa only [positiveTimeOfReal, NNReal.toReal, sub_zero] using
        norm_endpoint0_apply_le 0 (positiveTimeOfReal r).val (positiveTimeOfReal r).property
          (productL1 f f)
    _ ≤ smoothingConstant0 * Real.exp ((1 / 2 : ℝ) * (T : ℝ)) *
        r.val ^ (-(1 / 8 : ℝ)) * ‖u‖ ^ 2 :=
      mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp smoothingConstant0_pos.le) hpow)
        hprod (norm_nonneg _) (mul_nonneg (mul_nonneg smoothingConstant0_pos.le (Real.exp_nonneg _)) hpow)
    _ = heightDuhamelMajorant T u r.val := mul_right_comm _ _ _

theorem heightDuhamelMajorant_nonneg (T : ℝ≥0) (u : Trajectory T) (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ heightDuhamelMajorant T u r :=
  mul_nonneg (mul_nonneg (mul_nonneg smoothingConstant0_pos.le (Real.exp_nonneg _)) (sq_nonneg _))
    (Real.rpow_nonneg hr _)

theorem intervalIntegrable_heightDuhamelMajorant (T : ℝ≥0) (u : Trajectory T) (a b : ℝ) :
    IntervalIntegrable (heightDuhamelMajorant T u) volume a b :=
  (intervalIntegrable_heightSingularPower a b).const_mul _

theorem norm_heightDuhamelLagIntegrand_le (T : ℝ≥0) (u : Trajectory T) (t : TimeInterval T)
    (r : ℝ) (hr : 0 < r) : ‖heightDuhamelLagIntegrand T u t r‖ ≤ heightDuhamelMajorant T u r := by
  by_cases hrt : r ≤ (t : ℝ)
  · rw [heightDuhamelLagIntegrand_of_le T u t r hrt, heightDuhamelLagBase_of_pos T u t r hr]
    exact norm_heightDuhamelPositiveLag_le T u t ⟨r, hr⟩ hrt
  · rw [heightDuhamelLagIntegrand_of_lt T u t r (lt_of_not_ge hrt), norm_zero]
    exact heightDuhamelMajorant_nonneg T u r hr.le

theorem intervalIntegrable_heightDuhamelLagIntegrand (T : ℝ≥0) (u : Trajectory T)
    (t : TimeInterval T) : IntervalIntegrable (heightDuhamelLagIntegrand T u t) volume 0 (T : ℝ) := by
  apply (intervalIntegrable_heightDuhamelMajorant T u 0 T).mono_fun'
    (stronglyMeasurable_heightDuhamelLagIntegrand T u t).aestronglyMeasurable
  apply ae_restrict_of_forall_mem measurableSet_uIoc
  intro r hr
  rw [Set.uIoc_of_le (a := (0 : ℝ)) (b := (T : ℝ)) T.property] at hr
  exact norm_heightDuhamelLagIntegrand_le T u t r hr.1

theorem continuous_heightDuhamelLagBase_time (T : ℝ≥0) (u : Trajectory T)
    (r : ℝ) (hr : 0 < r) : Continuous (fun t => heightDuhamelLagBase T u t r) := by
  let lag : {r : ℝ // 0 < r} := ⟨r, hr⟩
  have hinput : Continuous (fun t : TimeInterval T => trajectoryExtend T u ((t : ℝ) - r)) :=
    (continuous_trajectoryExtend T u).comp (continuous_subtype_val.sub continuous_const)
  have hlag : Continuous (fun t => heightDuhamelPositiveLag T u t lag) :=
    (endpoint0 0 (positiveTimeOfReal lag).val (positiveTimeOfReal lag).property).continuous.comp
      ((productL1.continuous.comp hinput).clm_apply hinput)
  exact hlag.congr (fun t => (heightDuhamelLagBase_of_pos T u t r hr).symm)

theorem continuousAt_heightDuhamelLagIntegrand_time (T : ℝ≥0) (u : Trajectory T)
    (t₀ : TimeInterval T) (r : ℝ) (hr : 0 < r) (hne : r ≠ (t₀ : ℝ)) :
    ContinuousAt (fun t => heightDuhamelLagIntegrand T u t r) t₀ := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · apply (continuous_heightDuhamelLagBase_time T u r hr).continuousAt.congr_of_eventuallyEq
    filter_upwards [(continuous_subtype_val.tendsto t₀).eventually (eventually_gt_nhds hlt)] with t ht
    exact heightDuhamelLagIntegrand_of_le T u t r ht.le
  · apply (continuousAt_const (y := (0 : L2))).congr_of_eventuallyEq
    filter_upwards [(continuous_subtype_val.tendsto t₀).eventually (eventually_lt_nhds hgt)] with t ht
    exact heightDuhamelLagIntegrand_of_lt T u t r ht

/-- The actual L²-valued Bochner integral of the cut-off zero-order integrand. -/
def heightDuhamelValue (T : ℝ≥0) (u : Trajectory T) (t : TimeInterval T) : L2 :=
  ∫ r : ℝ in 0..(T : ℝ), heightDuhamelLagIntegrand T u t r

theorem continuous_heightDuhamelValue (T : ℝ≥0) (u : Trajectory T) :
    Continuous (heightDuhamelValue T u) := by
  apply continuous_iff_continuousAt.mpr
  intro t₀
  apply intervalIntegral.continuousAt_of_dominated_interval
    (bound := heightDuhamelMajorant T u)
    (Eventually.of_forall fun t => (stronglyMeasurable_heightDuhamelLagIntegrand T u t).aestronglyMeasurable)
    ?_ (intervalIntegrable_heightDuhamelMajorant T u 0 T) ?_
  · refine Eventually.of_forall fun t => Eventually.of_forall fun r hr => ?_
    rw [Set.uIoc_of_le (a := (0 : ℝ)) (b := (T : ℝ)) T.property] at hr
    exact norm_heightDuhamelLagIntegrand_le T u t r hr.1
  · filter_upwards [volume.ae_ne (t₀ : ℝ)] with r hne
    intro hr
    rw [Set.uIoc_of_le (a := (0 : ℝ)) (b := (T : ℝ)) T.property] at hr
    exact continuousAt_heightDuhamelLagIntegrand_time T u t₀ r hr.1 hne

def heightDuhamelTrajectory (T : ℝ≥0) (u : Trajectory T) : Trajectory T :=
  ⟨heightDuhamelValue T u, continuous_heightDuhamelValue T u⟩

theorem heightDuhamelTrajectory_apply (T : ℝ≥0) (u : Trajectory T) (t : TimeInterval T) :
    heightDuhamelTrajectory T u t = heightDuhamelValue T u t := rfl

theorem heightDuhamelValue_eq_lagIntegral (T : ℝ≥0) (u : Trajectory T) (t : TimeInterval T) :
    heightDuhamelValue T u t = ∫ r : ℝ in 0..(t : ℝ), heightDuhamelLagBase T u t r :=
  intervalIntegral.integral_indicator (a₁ := (0 : ℝ)) (a₂ := (t : ℝ)) (a₃ := (T : ℝ)) t.property

theorem heightDuhamelValue_initial (T : ℝ≥0) (u : Trajectory T) :
    heightDuhamelValue T u (initialTime T) = 0 :=
  (heightDuhamelValue_eq_lagIntegral T u (initialTime T)).trans intervalIntegral.integral_same

/-- The zero-order integrand in the original time variable. -/
def heightDuhamelOriginalIntegrand (T : ℝ≥0) (u : Trajectory T)
    (t : TimeInterval T) (s : ℝ) : L2 := heightDuhamelLagBase T u t ((t : ℝ) - s)

theorem intervalIntegrable_heightDuhamelLagBase (T : ℝ≥0) (u : Trajectory T)
    (t : TimeInterval T) : IntervalIntegrable (heightDuhamelLagBase T u t) volume 0 (t : ℝ) := by
  apply ((intervalIntegrable_heightDuhamelLagIntegrand T u t).mono_set
    (Set.uIcc_subset_uIcc_left (Set.Icc_subset_uIcc t.property))).congr_ae
  apply ae_restrict_of_forall_mem measurableSet_uIoc
  exact fun r hr => heightDuhamelLagIntegrand_of_le T u t r
    ((Set.uIoc_of_le (a := (0 : ℝ)) (b := (t : ℝ)) t.property.1 ▸ hr).2)

theorem intervalIntegrable_heightDuhamelOriginalIntegrand (T : ℝ≥0) (u : Trajectory T)
    (t : TimeInterval T) : IntervalIntegrable (heightDuhamelOriginalIntegrand T u t) volume 0 (t : ℝ) := by
  change IntervalIntegrable (fun s => heightDuhamelLagBase T u t ((t : ℝ) - s)) volume 0 (t : ℝ)
  simpa only [sub_self, sub_zero] using
    ((intervalIntegrable_heightDuhamelLagBase T u t).comp_sub_left (t : ℝ)).symm

theorem heightDuhamelValue_eq_originalIntegral (T : ℝ≥0) (u : Trajectory T) (t : TimeInterval T) :
    heightDuhamelValue T u t = ∫ s : ℝ in 0..(t : ℝ), heightDuhamelOriginalIntegrand T u t s := by
  rw [heightDuhamelValue_eq_lagIntegral]
  simpa only [heightDuhamelOriginalIntegrand, sub_self, sub_zero] using
    (intervalIntegral.integral_comp_sub_left (heightDuhamelLagBase T u t) (t : ℝ)
      (a := (0 : ℝ)) (b := (t : ℝ))).symm

theorem heightDuhamelOriginalIntegrand_of_mem (T : ℝ≥0) (u : Trajectory T)
    (t : TimeInterval T) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ)) (hst : s < (t : ℝ)) :
    heightDuhamelOriginalIntegrand T u t s =
      endpoint0 0 (positiveTimeOfReal ⟨(t : ℝ) - s, sub_pos.mpr hst⟩).val
        (positiveTimeOfReal ⟨(t : ℝ) - s, sub_pos.mpr hst⟩).property
        (productL1 (u ⟨s, hs⟩) (u ⟨s, hs⟩)) := by
  rw [heightDuhamelOriginalIntegrand, heightDuhamelLagBase_of_pos T u t _ (sub_pos.mpr hst)]
  simp only [heightDuhamelPositiveLag, sub_sub_cancel, trajectoryExtend_of_mem T u s hs]

theorem heightDuhamelOriginalIntegrand_terminal (T : ℝ≥0) (u : Trajectory T) (t : TimeInterval T) :
    heightDuhamelOriginalIntegrand T u t (t : ℝ) = 0 := by
  simpa only [heightDuhamelOriginalIntegrand, sub_self] using
    heightDuhamelLagBase_of_nonpos T u t 0 le_rfl

theorem norm_heightDuhamelValue_le (T : ℝ≥0) (u : Trajectory T) (t : TimeInterval T) :
    ‖heightDuhamelValue T u t‖ ≤ (8 / 7 : ℝ) * smoothingConstant0 *
      Real.exp ((1 / 2 : ℝ) * (T : ℝ)) * ‖u‖ ^ 2 * (t : ℝ) ^ (7 / 8 : ℝ) := by
  rw [heightDuhamelValue_eq_lagIntegral]
  calc
    _ ≤ ∫ r : ℝ in 0..(t : ℝ), heightDuhamelMajorant T u r :=
      intervalIntegral.norm_integral_le_of_norm_le t.property.1
        (Eventually.of_forall fun r hr => by
          rw [heightDuhamelLagBase_of_pos T u t r hr.1]
          exact norm_heightDuhamelPositiveLag_le T u t ⟨r, hr.1⟩ hr.2)
        (intervalIntegrable_heightDuhamelMajorant T u 0 t)
    _ = _ := by
      have hkernel := integral_heightSingularPower (timeNNReal t)
      change (∫ r : ℝ in 0..(t : ℝ), r ^ (-(1 / 8 : ℝ))) =
        (8 / 7 : ℝ) * (t : ℝ) ^ (7 / 8 : ℝ) at hkernel
      simp only [heightDuhamelMajorant, intervalIntegral.integral_const_mul]
      rw [hkernel]
      ring

theorem norm_heightDuhamelTrajectory_le (T : ℝ≥0) (u : Trajectory T) :
    ‖heightDuhamelTrajectory T u‖ ≤ heightDuhamelBound T * ‖u‖ ^ 2 := by
  apply ((heightDuhamelTrajectory T u).norm_le
    (mul_nonneg (heightDuhamelBound_nonneg T) (sq_nonneg _))).mpr
  intro t
  rw [heightDuhamelTrajectory_apply]
  refine (norm_heightDuhamelValue_le T u t).trans ?_
  rw [heightDuhamelBound, mul_right_comm _ ((T : ℝ) ^ (7 / 8 : ℝ)) (‖u‖ ^ 2)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow t.property.1 t.property.2 (by norm_num))
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) smoothingConstant0_pos.le) (Real.exp_nonneg _))
      (sq_nonneg _))

end KS
