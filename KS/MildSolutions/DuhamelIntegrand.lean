module

public import KS.Foundations.Trajectory
public import KS.Semigroup.TimeKernel
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The actual weighted L²-valued Duhamel integrand

The lag variable is r = t - s. Only the auxiliary integrand is zero at nonpositive
lag; the production endpoint still requires positive time. The upper cutoff
allows a fixed integration interval while retaining the exact time weight.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology
attribute [local instance] Classical.propDecidable

namespace KS

def duhamelPositiveLag (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (t : TimeInterval T) (r : {r : ℝ // 0 < r}) : L2 :=
  Real.exp (η * ((t : ℝ) - r.val)) •
    endpoint1 η (positiveTimeOfReal r).val (positiveTimeOfReal r).property
      (productL1 (trajectoryExtend T u ((t : ℝ) - r.val))
        (trajectoryExtend T v ((t : ℝ) - r.val)))

def duhamelLagBase (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) (t : TimeInterval T) (r : ℝ) : L2 :=
  if hr : r ∈ Set.Ioi (0 : ℝ) then duhamelPositiveLag η T u v t ⟨r, hr⟩ else 0

def duhamelLagIntegrand (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) (t : TimeInterval T) : ℝ → L2 :=
  (Set.Iic (t : ℝ)).indicator (duhamelLagBase η T u v t)

theorem continuous_duhamelPositiveLag (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) (t : TimeInterval T) :
    Continuous (duhamelPositiveLag η T u v t) :=
  ((continuous_const.mul (continuous_const.sub continuous_subtype_val)).rexp).smul
    ((continuous_endpoint1_real η).clm_apply
      ((productL1.continuous.comp ((continuous_trajectoryExtend T u).comp
        (continuous_const.sub continuous_subtype_val))).clm_apply
        ((continuous_trajectoryExtend T v).comp (continuous_const.sub continuous_subtype_val))))

theorem stronglyMeasurable_duhamelLagBase (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) (t : TimeInterval T) :
    StronglyMeasurable (duhamelLagBase η T u v t) :=
  (continuous_duhamelPositiveLag η T u v t).stronglyMeasurable.dite
    stronglyMeasurable_const measurableSet_Ioi

theorem stronglyMeasurable_duhamelLagIntegrand (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (t : TimeInterval T) : StronglyMeasurable (duhamelLagIntegrand η T u v t) :=
  (stronglyMeasurable_duhamelLagBase η T u v t).indicator measurableSet_Iic

theorem duhamelLagBase_of_pos (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) (t : TimeInterval T)
    (r : ℝ) (hr : 0 < r) :
    duhamelLagBase η T u v t r = duhamelPositiveLag η T u v t ⟨r, hr⟩ := dite_eq_left hr

theorem duhamelLagBase_of_nonpos (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) (t : TimeInterval T)
    (r : ℝ) (hr : r ≤ 0) : duhamelLagBase η T u v t r = 0 := dite_eq_right (not_lt.mpr hr)

theorem duhamelLagIntegrand_of_le (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) (t : TimeInterval T)
    (r : ℝ) (hr : r ≤ (t : ℝ)) :
    duhamelLagIntegrand η T u v t r = duhamelLagBase η T u v t r :=
  Set.indicator_of_mem (s := Set.Iic (t : ℝ)) hr _

theorem duhamelLagIntegrand_of_lt (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) (t : TimeInterval T)
    (r : ℝ) (hr : (t : ℝ) < r) : duhamelLagIntegrand η T u v t r = 0 :=
  Set.indicator_of_notMem (s := Set.Iic (t : ℝ)) (not_le.mpr hr) _

def duhamelMajorant (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) (r : ℝ) : ℝ :=
  smoothingConstant1 * Real.exp (duhamelExponent η * (T : ℝ)) * ‖u‖ * ‖v‖ *
    r ^ (-(3 / 8 : ℝ))

theorem norm_duhamelPositiveLag_le (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (t : TimeInterval T) (r : {r : ℝ // 0 < r}) (hrt : r.val ≤ (t : ℝ)) :
    ‖duhamelPositiveLag η T u v t r‖ ≤ duhamelMajorant η T u v r.val := by
  rw [duhamelPositiveLag, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  apply (mul_le_mul_of_nonneg_left (norm_endpoint1_productL1_le η
    (positiveTimeOfReal r).val (positiveTimeOfReal r).property _ _) (Real.exp_nonneg _)).trans
  have hn := mul_le_mul (norm_trajectoryExtend_le T u ((t : ℝ) - r.val))
    (norm_trajectoryExtend_le T v ((t : ℝ) - r.val))
    (norm_nonneg (trajectoryExtend T v ((t : ℝ) - r.val))) (norm_nonneg u)
  simpa only [positiveTimeOfReal, NNReal.toReal, duhamelMajorant, mul_assoc, mul_left_comm, mul_comm] using
    mul_le_mul_of_nonneg_left
      (mul_le_mul (weighted_endpoint_exp_le η T t.val r.val r.property.le hrt t.property.2) hn
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_nonneg _))
      (mul_nonneg smoothingConstant1_pos.le (Real.rpow_nonneg r.property.le (-(3 / 8 : ℝ))))

theorem duhamelMajorant_nonneg (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ duhamelMajorant η T u v r :=
  mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg smoothingConstant1_pos.le (Real.exp_nonneg _)) (norm_nonneg u)) (norm_nonneg v))
    (Real.rpow_nonneg hr _)

theorem intervalIntegrable_duhamelMajorant (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) :
    IntervalIntegrable (duhamelMajorant η T u v) volume 0 (T : ℝ) :=
  (intervalIntegrable_singularPower 0 T).const_mul _

theorem norm_duhamelLagIntegrand_le (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (t : TimeInterval T) (r : ℝ) (hr : 0 < r) :
    ‖duhamelLagIntegrand η T u v t r‖ ≤ duhamelMajorant η T u v r := by
  by_cases hrt : r ≤ (t : ℝ)
  · simpa only [duhamelLagIntegrand_of_le η T u v t r hrt, duhamelLagBase_of_pos η T u v t r hr]
      using norm_duhamelPositiveLag_le η T u v t ⟨r, hr⟩ hrt
  · simpa only [duhamelLagIntegrand_of_lt η T u v t r (lt_of_not_ge hrt), norm_zero]
      using duhamelMajorant_nonneg η T u v r hr.le

theorem intervalIntegrable_duhamelLagIntegrand (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (t : TimeInterval T) : IntervalIntegrable (duhamelLagIntegrand η T u v t) volume 0 (T : ℝ) := by
  apply (intervalIntegrable_duhamelMajorant η T u v).mono_fun'
    (stronglyMeasurable_duhamelLagIntegrand η T u v t).aestronglyMeasurable
  apply ae_restrict_of_forall_mem measurableSet_uIoc
  intro r hr
  rw [Set.uIoc_of_le (a := (0 : ℝ)) (b := (T : ℝ)) T.property] at hr
  exact norm_duhamelLagIntegrand_le η T u v t r hr.1

theorem continuous_duhamelPositiveLag_time (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (r : {r : ℝ // 0 < r}) : Continuous (fun t => duhamelPositiveLag η T u v t r) :=
  ((continuous_const.mul (continuous_subtype_val.sub continuous_const)).rexp).smul
    ((endpoint1 η (positiveTimeOfReal r).val (positiveTimeOfReal r).property).continuous.comp
      ((productL1.continuous.comp ((continuous_trajectoryExtend T u).comp
        (continuous_subtype_val.sub continuous_const))).clm_apply
        ((continuous_trajectoryExtend T v).comp (continuous_subtype_val.sub continuous_const))))

theorem continuous_duhamelLagBase_time (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (r : ℝ) (hr : 0 < r) : Continuous (fun t => duhamelLagBase η T u v t r) :=
  (continuous_duhamelPositiveLag_time η T u v ⟨r, hr⟩).congr
    (fun t => (duhamelLagBase_of_pos η T u v t r hr).symm)

theorem continuousAt_duhamelLagIntegrand_time (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (t₀ : TimeInterval T) (r : ℝ) (hr : 0 < r) (hne : r ≠ (t₀ : ℝ)) :
    ContinuousAt (fun t => duhamelLagIntegrand η T u v t r) t₀ := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · apply (continuous_duhamelLagBase_time η T u v r hr).continuousAt.congr_of_eventuallyEq
    filter_upwards [(continuous_subtype_val.tendsto t₀).eventually (eventually_gt_nhds hlt)] with t ht
    exact duhamelLagIntegrand_of_le η T u v t r ht.le
  · apply (continuousAt_const (y := (0 : L2))).congr_of_eventuallyEq
    filter_upwards [(continuous_subtype_val.tendsto t₀).eventually (eventually_lt_nhds hgt)] with t ht
    exact duhamelLagIntegrand_of_lt η T u v t r ht

def duhamelValue (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) (t : TimeInterval T) : L2 :=
  ∫ r : ℝ in 0..(T : ℝ), duhamelLagIntegrand η T u v t r

theorem continuous_duhamelValue (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) :
    Continuous (duhamelValue η T u v) := by
  apply continuous_iff_continuousAt.mpr
  intro t₀
  apply intervalIntegral.continuousAt_of_dominated_interval
    (bound := duhamelMajorant η T u v)
    (Eventually.of_forall fun t => (stronglyMeasurable_duhamelLagIntegrand η T u v t).aestronglyMeasurable)
    ?_ (intervalIntegrable_duhamelMajorant η T u v) ?_
  · refine Eventually.of_forall fun t => Eventually.of_forall fun r hr => ?_
    rw [Set.uIoc_of_le (a := (0 : ℝ)) (b := (T : ℝ)) T.property] at hr
    exact norm_duhamelLagIntegrand_le η T u v t r hr.1
  · filter_upwards [volume.ae_ne (t₀ : ℝ)] with r hne
    intro hr
    rw [Set.uIoc_of_le (a := (0 : ℝ)) (b := (T : ℝ)) T.property] at hr
    exact continuousAt_duhamelLagIntegrand_time η T u v t₀ r hr.1 hne

def duhamelTrajectory (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) : Trajectory T :=
  ⟨duhamelValue η T u v, continuous_duhamelValue η T u v⟩

theorem duhamelTrajectory_apply (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) (t : TimeInterval T) :
    duhamelTrajectory η T u v t = duhamelValue η T u v t := rfl

theorem duhamelValue_eq_lagIntegral (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) (t : TimeInterval T) :
    duhamelValue η T u v t = ∫ r : ℝ in 0..(t : ℝ), duhamelLagBase η T u v t r :=
  intervalIntegral.integral_indicator (a₁ := (0 : ℝ)) (a₂ := (t : ℝ)) (a₃ := (T : ℝ)) t.property

theorem duhamelValue_initial (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) :
    duhamelValue η T u v (initialTime T) = 0 :=
  (duhamelValue_eq_lagIntegral η T u v (initialTime T)).trans (intervalIntegral.integral_same)

end KS
