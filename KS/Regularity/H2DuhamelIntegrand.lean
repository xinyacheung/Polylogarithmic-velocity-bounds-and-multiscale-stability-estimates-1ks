module

public import KS.Foundations.H2RealScalars
public import KS.Semigroup.H2TimeKernel
public import KS.MildSolutions.DuhamelIntegrand

/-! # The weighted H²-valued lag integral for continuous L² trajectories -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology
attribute [local instance] Classical.propDecidable

namespace KS

def duhamelH2PositiveLag (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (t : TimeInterval T) (r : {r : ℝ // 0 < r}) : H2 :=
  Real.exp (η * ((t : ℝ) - r.val)) •
    endpoint1H2 η (positiveTimeOfReal r).val (positiveTimeOfReal r).property
      (productL1 (trajectoryExtend T u ((t : ℝ) - r.val))
        (trajectoryExtend T v ((t : ℝ) - r.val)))

def duhamelH2LagBase (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (t : TimeInterval T) (r : ℝ) : H2 :=
  if hr : r ∈ Set.Ioi (0 : ℝ) then duhamelH2PositiveLag η T u v t ⟨r, hr⟩ else 0

def duhamelH2LagIntegrand (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (t : TimeInterval T) : ℝ → H2 :=
  (Set.Iic (t : ℝ)).indicator (duhamelH2LagBase η T u v t)

theorem continuous_duhamelH2PositiveLag (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) (t : TimeInterval T) :
    Continuous (duhamelH2PositiveLag η T u v t) :=
  ((continuous_const.mul (continuous_const.sub continuous_subtype_val)).rexp).smul
    ((continuous_endpoint1H2_real η).clm_apply
      ((productL1.continuous.comp ((continuous_trajectoryExtend T u).comp
        (continuous_const.sub continuous_subtype_val))).clm_apply
        ((continuous_trajectoryExtend T v).comp (continuous_const.sub continuous_subtype_val))))

theorem stronglyMeasurable_duhamelH2LagBase (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (t : TimeInterval T) : StronglyMeasurable (duhamelH2LagBase η T u v t) :=
  (continuous_duhamelH2PositiveLag η T u v t).stronglyMeasurable.dite
    stronglyMeasurable_const measurableSet_Ioi

theorem stronglyMeasurable_duhamelH2LagIntegrand (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (t : TimeInterval T) : StronglyMeasurable (duhamelH2LagIntegrand η T u v t) :=
  (stronglyMeasurable_duhamelH2LagBase η T u v t).indicator measurableSet_Iic

theorem duhamelH2LagBase_of_pos (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) (t : TimeInterval T)
    (r : ℝ) (hr : 0 < r) :
    duhamelH2LagBase η T u v t r = duhamelH2PositiveLag η T u v t ⟨r, hr⟩ :=
  dite_eq_left hr

theorem duhamelH2LagBase_of_nonpos (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) (t : TimeInterval T)
    (r : ℝ) (hr : r ≤ 0) : duhamelH2LagBase η T u v t r = 0 :=
  dite_eq_right (not_lt.mpr hr)

theorem duhamelH2LagIntegrand_of_le (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) (t : TimeInterval T)
    (r : ℝ) (hr : r ≤ (t : ℝ)) :
    duhamelH2LagIntegrand η T u v t r = duhamelH2LagBase η T u v t r :=
  Set.indicator_of_mem (s := Set.Iic (t : ℝ)) hr _

theorem duhamelH2LagIntegrand_of_lt (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) (t : TimeInterval T)
    (r : ℝ) (hr : (t : ℝ) < r) : duhamelH2LagIntegrand η T u v t r = 0 :=
  Set.indicator_of_notMem (s := Set.Iic (t : ℝ)) (not_le.mpr hr) _

theorem h2N2_smul_real (a : ℝ) (U : H2) : h2N2 (a • U) = ‖a‖ * h2N2 U :=
  (congrArg norm ((h2Jphys.restrictScalars ℝ).map_smul a U)).trans (norm_smul a (h2Jphys U))

theorem h2N2_duhamelH2PositiveLag_le_weighted (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (t : TimeInterval T) (r : {r : ℝ // 0 < r}) :
    h2N2 (duhamelH2PositiveLag η T u v t r) ≤
      h2WeightedEndpointKernel η (t : ℝ) r.val * (‖u‖ * ‖v‖) :=
  let s := (t : ℝ) - r.val
  let g := productL1 (trajectoryExtend T u s) (trajectoryExtend T v s)
  have hg : ‖g‖ ≤ ‖u‖ * ‖v‖ :=
    (norm_productL1_le _ _).trans (mul_le_mul (norm_trajectoryExtend_le T u s)
      (norm_trajectoryExtend_le T v s) (norm_nonneg _) (norm_nonneg u))
  calc
    h2N2 (duhamelH2PositiveLag η T u v t r) =
        Real.exp (η * s) * h2N2 (endpoint1H2 η (positiveTimeOfReal r).val
          (positiveTimeOfReal r).property g) := by
      simp only [duhamelH2PositiveLag, h2N2_smul_real, Real.norm_of_nonneg (Real.exp_nonneg _), s, g]
    _ ≤ h2WeightedEndpointKernel η (t : ℝ) r.val * ‖g‖ := by
      simpa only [h2WeightedEndpointKernel, h2EndpointSingularKernel, positiveTimeOfReal,
        NNReal.toReal, mul_assoc, s] using
        mul_le_mul_of_nonneg_left
          (h2N2_endpoint1H2_le η (positiveTimeOfReal r).val (positiveTimeOfReal r).property g)
          (Real.exp_nonneg (η * s))
    _ ≤ _ := mul_le_mul_of_nonneg_left hg
      (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
        (h2EndpointSingularKernel_nonneg r.val r.property.le))

def duhamelH2Majorant (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) (r : ℝ) : ℝ :=
  Real.exp (duhamelExponent η * (T : ℝ)) * h2EndpointSingularKernel r * (‖u‖ * ‖v‖)

theorem intervalIntegrable_duhamelH2Majorant (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) :
    IntervalIntegrable (duhamelH2Majorant η T u v) volume 0 (T : ℝ) :=
  ((intervalIntegrable_h2EndpointSingularKernel 0 T).const_mul _).mul_const _

theorem norm_duhamelH2LagIntegrand_le (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (t : TimeInterval T) (r : ℝ) (hr : 0 < r) :
    ‖duhamelH2LagIntegrand η T u v t r‖ ≤ duhamelH2Majorant η T u v r :=
  (le_or_gt r (t : ℝ)).elim
    (fun hrt => by
      simpa only [duhamelH2LagIntegrand_of_le η T u v t r hrt,
        duhamelH2LagBase_of_pos η T u v t r hr, duhamelH2Majorant] using
        (norm_le_h2N2 (duhamelH2PositiveLag η T u v t ⟨r, hr⟩)).trans
          ((h2N2_duhamelH2PositiveLag_le_weighted η T u v t ⟨r, hr⟩).trans
            (mul_le_mul_of_nonneg_right (h2WeightedEndpointKernel_le η T t r hr.le hrt t.property.2)
              (mul_nonneg (norm_nonneg u) (norm_nonneg v)))))
    (fun htr => by
      simpa only [duhamelH2LagIntegrand_of_lt η T u v t r htr, norm_zero, duhamelH2Majorant] using
        mul_nonneg (mul_nonneg (Real.exp_nonneg (duhamelExponent η * (T : ℝ)))
          (h2EndpointSingularKernel_nonneg r hr.le)) (mul_nonneg (norm_nonneg u) (norm_nonneg v)))

theorem intervalIntegrable_duhamelH2LagIntegrand (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (t : TimeInterval T) : IntervalIntegrable (duhamelH2LagIntegrand η T u v t) volume 0 (T : ℝ) :=
  (intervalIntegrable_duhamelH2Majorant η T u v).mono_fun'
    (stronglyMeasurable_duhamelH2LagIntegrand η T u v t).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_uIoc fun r hr =>
      norm_duhamelH2LagIntegrand_le η T u v t r
        ((Set.uIoc_of_le (a := (0 : ℝ)) (b := (T : ℝ)) T.property ▸ hr).1))

theorem continuous_duhamelH2PositiveLag_time (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (r : {r : ℝ // 0 < r}) : Continuous (fun t => duhamelH2PositiveLag η T u v t r) :=
  ((continuous_const.mul (continuous_subtype_val.sub continuous_const)).rexp).smul
    ((endpoint1H2 η (positiveTimeOfReal r).val (positiveTimeOfReal r).property).continuous.comp
      ((productL1.continuous.comp ((continuous_trajectoryExtend T u).comp
        (continuous_subtype_val.sub continuous_const))).clm_apply
        ((continuous_trajectoryExtend T v).comp (continuous_subtype_val.sub continuous_const))))

theorem continuousAt_duhamelH2LagIntegrand_time (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (t₀ : TimeInterval T) (r : ℝ) (hr : 0 < r) (hne : r ≠ (t₀ : ℝ)) :
    ContinuousAt (fun t => duhamelH2LagIntegrand η T u v t r) t₀ :=
  (lt_or_gt_of_ne hne).elim
    (fun hlt => (continuous_duhamelH2PositiveLag_time η T u v ⟨r, hr⟩).continuousAt.congr_of_eventuallyEq
      (by
        filter_upwards [(continuous_subtype_val.tendsto t₀).eventually (eventually_gt_nhds hlt)]
          with t ht using (duhamelH2LagIntegrand_of_le η T u v t r ht.le).trans
            (duhamelH2LagBase_of_pos η T u v t r hr)))
    (fun hgt => (continuousAt_const (y := (0 : H2))).congr_of_eventuallyEq (by
      filter_upwards [(continuous_subtype_val.tendsto t₀).eventually (eventually_lt_nhds hgt)]
        with t ht using duhamelH2LagIntegrand_of_lt η T u v t r ht))

def duhamelH2Value (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) (t : TimeInterval T) : H2 :=
  ∫ r : ℝ in 0..(T : ℝ), duhamelH2LagIntegrand η T u v t r

theorem continuous_duhamelH2Value (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) :
    Continuous (duhamelH2Value η T u v) :=
  continuous_iff_continuousAt.mpr fun t₀ => intervalIntegral.continuousAt_of_dominated_interval
    (bound := duhamelH2Majorant η T u v)
    (Eventually.of_forall fun t =>
      (stronglyMeasurable_duhamelH2LagIntegrand η T u v t).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun r hr =>
      norm_duhamelH2LagIntegrand_le η T u v t r
        ((Set.uIoc_of_le (a := (0 : ℝ)) (b := (T : ℝ)) T.property ▸ hr).1))
    (intervalIntegrable_duhamelH2Majorant η T u v)
    (by
      filter_upwards [volume.ae_ne (t₀ : ℝ)] with r hne using fun hr =>
        continuousAt_duhamelH2LagIntegrand_time η T u v t₀ r
          ((Set.uIoc_of_le (a := (0 : ℝ)) (b := (T : ℝ)) T.property ▸ hr).1) hne)

end KS
