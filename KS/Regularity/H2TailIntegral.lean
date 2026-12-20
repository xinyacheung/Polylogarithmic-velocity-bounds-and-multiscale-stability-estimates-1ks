module

public import KS.Regularity.H2TailIntegrand

/-! # Continuous H² tail integrals, the original time variable, and their projections -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped NNReal Topology
attribute [local instance] Classical.propDecidable

namespace KS

theorem h2TailLength_mem {a T : ℝ≥0} (t : Set.Icc (a : ℝ) (T : ℝ)) :
    (t : ℝ) - (a : ℝ) ∈ Set.Icc (0 : ℝ) ((T : ℝ) - (a : ℝ)) :=
  ⟨sub_nonneg.mpr t.property.1, sub_le_sub_right t.property.2 _⟩

def h2TailLagIntegrand (η : ℝ) {a T : ℝ≥0} (haT : a ≤ T)
    (g : C(Set.Icc (a : ℝ) (T : ℝ), L2)) (t : Set.Icc (a : ℝ) (T : ℝ)) : ℝ → H2 :=
  (Set.Iic ((t : ℝ) - (a : ℝ))).indicator (h2TailLagBase η haT g (t : ℝ))

theorem h2TailLagIntegrand_of_le (η : ℝ) {a T : ℝ≥0} (haT : a ≤ T)
    (g : C(Set.Icc (a : ℝ) (T : ℝ), L2)) (t : Set.Icc (a : ℝ) (T : ℝ))
    (r : ℝ) (hr : r ≤ (t : ℝ) - (a : ℝ)) :
    h2TailLagIntegrand η haT g t r = h2TailLagBase η haT g (t : ℝ) r :=
  Set.indicator_of_mem (s := Set.Iic ((t : ℝ) - (a : ℝ))) hr _

theorem h2TailLagIntegrand_of_lt (η : ℝ) {a T : ℝ≥0} (haT : a ≤ T)
    (g : C(Set.Icc (a : ℝ) (T : ℝ), L2)) (t : Set.Icc (a : ℝ) (T : ℝ))
    (r : ℝ) (hr : (t : ℝ) - (a : ℝ) < r) :
    h2TailLagIntegrand η haT g t r = 0 :=
  Set.indicator_of_notMem (s := Set.Iic ((t : ℝ) - (a : ℝ))) (not_le.mpr hr) _

theorem stronglyMeasurable_h2TailLagIntegrand (η : ℝ) {a T : ℝ≥0} (haT : a ≤ T)
    (g : C(Set.Icc (a : ℝ) (T : ℝ), L2)) (t : Set.Icc (a : ℝ) (T : ℝ)) :
    StronglyMeasurable (h2TailLagIntegrand η haT g t) :=
  (stronglyMeasurable_h2TailLagBase η haT g t).indicator measurableSet_Iic

theorem norm_h2TailLagIntegrand_le (η : ℝ) {a T : ℝ≥0} (haT : a ≤ T)
    (g : C(Set.Icc (a : ℝ) (T : ℝ), L2)) (t : Set.Icc (a : ℝ) (T : ℝ))
    (r : ℝ) (hr : 0 < r) :
    ‖h2TailLagIntegrand η haT g t r‖ ≤ h2TailMajorant η g r := by
  rcases le_or_gt r ((t : ℝ) - (a : ℝ)) with hrt | htr
  · rw [h2TailLagIntegrand_of_le η haT g t r hrt, h2TailLagBase_of_pos η haT g t r hr]
    exact (norm_le_h2N2 _).trans (h2N2_h2TailPositiveLag_le η haT g t ⟨r, hr⟩ hrt)
  · rw [h2TailLagIntegrand_of_lt η haT g t r htr, norm_zero]
    exact h2TailMajorant_nonneg η g r hr.le

theorem intervalIntegrable_h2TailLagIntegrand (η : ℝ) {a T : ℝ≥0} (haT : a ≤ T)
    (g : C(Set.Icc (a : ℝ) (T : ℝ), L2)) (t : Set.Icc (a : ℝ) (T : ℝ)) :
    IntervalIntegrable (h2TailLagIntegrand η haT g t) volume 0 ((T : ℝ) - (a : ℝ)) := by
  have hlength : (0 : ℝ) ≤ (T : ℝ) - (a : ℝ) := sub_nonneg.mpr haT
  exact (intervalIntegrable_h2TailMajorant η g 0 ((T : ℝ) - (a : ℝ))).mono_fun'
    (stronglyMeasurable_h2TailLagIntegrand η haT g t).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_uIoc fun r hr =>
      norm_h2TailLagIntegrand_le η haT g t r ((Set.uIoc_of_le hlength ▸ hr).1))

theorem continuousAt_h2TailLagIntegrand_time (η : ℝ) {a T : ℝ≥0} (haT : a ≤ T)
    (g : C(Set.Icc (a : ℝ) (T : ℝ), L2)) (t₀ : Set.Icc (a : ℝ) (T : ℝ))
    (r : ℝ) (hr : 0 < r) (hne : r ≠ (t₀ : ℝ) - (a : ℝ)) :
    ContinuousAt (fun t => h2TailLagIntegrand η haT g t r) t₀ := by
  have htime : Continuous (fun t : Set.Icc (a : ℝ) (T : ℝ) => (t : ℝ) - (a : ℝ)) :=
    continuous_subtype_val.sub continuous_const
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpos : Continuous (fun t : Set.Icc (a : ℝ) (T : ℝ) =>
        h2TailPositiveLag η haT g (t : ℝ) ⟨r, hr⟩) :=
      (continuous_h2TailPositiveLag η haT g).comp (continuous_subtype_val.prodMk continuous_const)
    apply hpos.continuousAt.congr_of_eventuallyEq
    filter_upwards [(htime.tendsto t₀).eventually (eventually_gt_nhds hlt)] with t ht
    exact (h2TailLagIntegrand_of_le η haT g t r ht.le).trans
      (h2TailLagBase_of_pos η haT g t r hr)
  · apply (continuousAt_const (y := (0 : H2))).congr_of_eventuallyEq
    filter_upwards [(htime.tendsto t₀).eventually (eventually_lt_nhds hgt)] with t ht
    exact h2TailLagIntegrand_of_lt η haT g t r ht

theorem continuous_h2TailLagIntegral (η : ℝ) {a T : ℝ≥0} (haT : a ≤ T)
    (g : C(Set.Icc (a : ℝ) (T : ℝ), L2)) :
    Continuous (fun t => ∫ r : ℝ in 0..((T : ℝ) - (a : ℝ)), h2TailLagIntegrand η haT g t r) := by
  have hlength : (0 : ℝ) ≤ (T : ℝ) - (a : ℝ) := sub_nonneg.mpr haT
  exact continuous_iff_continuousAt.mpr fun t₀ =>
    intervalIntegral.continuousAt_of_dominated_interval (bound := h2TailMajorant η g)
      (Eventually.of_forall fun t =>
        (stronglyMeasurable_h2TailLagIntegrand η haT g t).aestronglyMeasurable)
      (Eventually.of_forall fun t => Eventually.of_forall fun r hr =>
        norm_h2TailLagIntegrand_le η haT g t r ((Set.uIoc_of_le hlength ▸ hr).1))
      (intervalIntegrable_h2TailMajorant η g 0 ((T : ℝ) - (a : ℝ)))
      (by
        filter_upwards [volume.ae_ne ((t₀ : ℝ) - (a : ℝ))] with r hne using fun hr =>
          continuousAt_h2TailLagIntegrand_time η haT g t₀ r
            ((Set.uIoc_of_le hlength ▸ hr).1) hne)

def h2TailIntegral (η : ℝ) {a T : ℝ≥0} (haT : a ≤ T)
    (g : C(Set.Icc (a : ℝ) (T : ℝ), L2)) : C(Set.Icc (a : ℝ) (T : ℝ), H2) :=
  ⟨fun t => ∫ r : ℝ in 0..((T : ℝ) - (a : ℝ)), h2TailLagIntegrand η haT g t r,
    continuous_h2TailLagIntegral η haT g⟩

theorem h2TailIntegral_eq_lagIntegral (η : ℝ) {a T : ℝ≥0} (haT : a ≤ T)
    (g : C(Set.Icc (a : ℝ) (T : ℝ), L2)) (t : Set.Icc (a : ℝ) (T : ℝ)) :
    h2TailIntegral η haT g t =
      ∫ r : ℝ in 0..((t : ℝ) - (a : ℝ)), h2TailLagBase η haT g (t : ℝ) r :=
  intervalIntegral.integral_indicator (h2TailLength_mem t)

theorem intervalIntegrable_h2TailLagBase (η : ℝ) {a T : ℝ≥0} (haT : a ≤ T)
    (g : C(Set.Icc (a : ℝ) (T : ℝ), L2)) (t : Set.Icc (a : ℝ) (T : ℝ)) :
    IntervalIntegrable (h2TailLagBase η haT g (t : ℝ)) volume 0 ((t : ℝ) - (a : ℝ)) := by
  apply ((intervalIntegrable_h2TailLagIntegrand η haT g t).mono_set
    (Set.uIcc_subset_uIcc_left (Set.Icc_subset_uIcc (h2TailLength_mem t)))).congr_ae
  apply ae_restrict_of_forall_mem measurableSet_uIoc
  intro r hr
  exact h2TailLagIntegrand_of_le η haT g t r ((Set.uIoc_of_le (h2TailLength_mem t).1 ▸ hr).2)

/-- The original time variable uses the same lag kernel. -/
def h2TailOriginalIntegrand (η : ℝ) {a T : ℝ≥0} (haT : a ≤ T)
    (g : C(Set.Icc (a : ℝ) (T : ℝ), L2)) (t s : ℝ) : H2 :=
  h2TailLagBase η haT g t (t - s)

theorem stronglyMeasurable_h2TailOriginalIntegrand (η : ℝ) {a T : ℝ≥0} (haT : a ≤ T)
    (g : C(Set.Icc (a : ℝ) (T : ℝ), L2)) (t : ℝ) :
    StronglyMeasurable (h2TailOriginalIntegrand η haT g t) :=
  (stronglyMeasurable_h2TailLagBase η haT g t).comp_measurable (measurable_const.sub measurable_id)

theorem h2TailOriginalIntegrand_of_lt (η : ℝ) {a T : ℝ≥0} (haT : a ≤ T)
    (g : C(Set.Icc (a : ℝ) (T : ℝ), L2)) (t s : ℝ) (hst : s < t) :
    h2TailOriginalIntegrand η haT g t s = Real.exp (η * s) •
      evolutionD1ToH2 η (positiveTimeOfReal ⟨t - s, sub_pos.mpr hst⟩).val
        (positiveTimeOfReal ⟨t - s, sub_pos.mpr hst⟩).property (h2TailInputExtend haT g s) := by
  rw [h2TailOriginalIntegrand, h2TailLagBase_of_pos η haT g t _ (sub_pos.mpr hst)]
  simp only [h2TailPositiveLag, sub_sub_cancel]

theorem h2TailIntegral_eq_originalIntegral (η : ℝ) {a T : ℝ≥0} (haT : a ≤ T)
    (g : C(Set.Icc (a : ℝ) (T : ℝ), L2)) (t : Set.Icc (a : ℝ) (T : ℝ)) :
    h2TailIntegral η haT g t =
      ∫ s : ℝ in (a : ℝ)..(t : ℝ), h2TailOriginalIntegrand η haT g (t : ℝ) s := by
  rw [h2TailIntegral_eq_lagIntegral]
  simpa only [h2TailOriginalIntegrand, sub_self] using
    (intervalIntegral.integral_comp_sub_left (h2TailLagBase η haT g (t : ℝ)) (t : ℝ)
      (a := (a : ℝ)) (b := (t : ℝ))).symm

theorem intervalIntegrable_h2TailOriginalIntegrand (η : ℝ) {a T : ℝ≥0} (haT : a ≤ T)
    (g : C(Set.Icc (a : ℝ) (T : ℝ), L2)) (t : Set.Icc (a : ℝ) (T : ℝ)) :
    IntervalIntegrable (h2TailOriginalIntegrand η haT g (t : ℝ)) volume (a : ℝ) (t : ℝ) := by
  change IntervalIntegrable (fun s => h2TailLagBase η haT g (t : ℝ) ((t : ℝ) - s))
    volume (a : ℝ) (t : ℝ)
  simpa only [sub_zero, sub_sub_cancel] using
    ((intervalIntegrable_h2TailLagBase η haT g t).comp_sub_left (t : ℝ)).symm

theorem h2TailIntegral_eq_zero_of_eq_left (η : ℝ) {a T : ℝ≥0} (haT : a ≤ T)
    (g : C(Set.Icc (a : ℝ) (T : ℝ), L2)) (t : Set.Icc (a : ℝ) (T : ℝ)) (ht : (t : ℝ) = (a : ℝ)) :
    h2TailIntegral η haT g t = 0 := by
  rw [h2TailIntegral_eq_originalIntegral, ht, intervalIntegral.integral_same]

/-- The projected kernel written in the original time variable. -/
def tailDerivativeIntegrand (η : ℝ) (B : PositiveTime → L2 →L[ℂ] L2)
    {a T : ℝ≥0} (haT : a ≤ T) (g : C(Set.Icc (a : ℝ) (T : ℝ), L2)) (t s : ℝ) : L2 :=
  if hst : s < t then Real.exp (η * s) •
    B (positiveTimeOfReal ⟨t - s, sub_pos.mpr hst⟩) (h2TailInputExtend haT g s) else 0

theorem tailDerivativeIntegrand_of_mem (η : ℝ) (B : PositiveTime → L2 →L[ℂ] L2)
    {a T : ℝ≥0} (haT : a ≤ T) (g : C(Set.Icc (a : ℝ) (T : ℝ), L2)) (t s : ℝ)
    (hs : s ∈ Set.Icc (a : ℝ) (T : ℝ)) (hst : s < t) :
    tailDerivativeIntegrand η B haT g t s =
      Real.exp (η * s) • B (positiveTimeOfReal ⟨t - s, sub_pos.mpr hst⟩) (g ⟨s, hs⟩) := by
  rw [tailDerivativeIntegrand, dite_eq_left hst, h2TailInputExtend_of_mem haT g s hs]

theorem project_h2TailOriginalIntegrand (η : ℝ) (P : H2 →L[ℂ] L2)
    (B : PositiveTime → L2 →L[ℂ] L2)
    (hP : ∀ (r : PositiveTime) (f : L2), P (evolutionD1ToH2 η r.val r.property f) = B r f)
    {a T : ℝ≥0} (haT : a ≤ T) (g : C(Set.Icc (a : ℝ) (T : ℝ), L2)) (t s : ℝ) :
    P (h2TailOriginalIntegrand η haT g t s) = tailDerivativeIntegrand η B haT g t s := by
  by_cases hst : s < t
  · rw [h2TailOriginalIntegrand_of_lt η haT g t s hst, tailDerivativeIntegrand, dite_eq_left hst,
      ContinuousLinearMap.map_smul_of_tower, hP]
  · rw [h2TailOriginalIntegrand, h2TailLagBase_of_nonpos η haT g t _ (sub_nonpos.mpr (le_of_not_gt hst)),
      map_zero, tailDerivativeIntegrand, dite_eq_right hst]

theorem intervalIntegrable_tailDerivativeIntegrand (η : ℝ) (P : H2 →L[ℂ] L2)
    (B : PositiveTime → L2 →L[ℂ] L2)
    (hP : ∀ (r : PositiveTime) (f : L2), P (evolutionD1ToH2 η r.val r.property f) = B r f)
    {a T : ℝ≥0} (haT : a ≤ T) (g : C(Set.Icc (a : ℝ) (T : ℝ), L2)) (t : Set.Icc (a : ℝ) (T : ℝ)) :
    IntervalIntegrable (tailDerivativeIntegrand η B haT g (t : ℝ)) volume (a : ℝ) (t : ℝ) := by
  have hI := intervalIntegrable_h2TailOriginalIntegrand η haT g t
  refine (show IntervalIntegrable (fun s => P (h2TailOriginalIntegrand η haT g (t : ℝ) s))
    volume (a : ℝ) (t : ℝ) from ⟨P.integrable_comp hI.1, P.integrable_comp hI.2⟩).congr_ae ?_
  exact Eventually.of_forall (project_h2TailOriginalIntegrand η P B hP haT g (t : ℝ))

theorem project_h2TailIntegral (η : ℝ) (P : H2 →L[ℂ] L2)
    (B : PositiveTime → L2 →L[ℂ] L2)
    (hP : ∀ (r : PositiveTime) (f : L2), P (evolutionD1ToH2 η r.val r.property f) = B r f)
    {a T : ℝ≥0} (haT : a ≤ T) (g : C(Set.Icc (a : ℝ) (T : ℝ), L2)) (t : Set.Icc (a : ℝ) (T : ℝ)) :
    P (h2TailIntegral η haT g t) =
      ∫ s : ℝ in (a : ℝ)..(t : ℝ), tailDerivativeIntegrand η B haT g (t : ℝ) s := by
  rw [h2TailIntegral_eq_originalIntegral,
    ← P.intervalIntegral_comp_comm (intervalIntegrable_h2TailOriginalIntegrand η haT g t)]
  exact intervalIntegral.integral_congr fun s _ =>
    project_h2TailOriginalIntegrand η P B hP haT g (t : ℝ) s

theorem h2ToL2_h2TailIntegral (η : ℝ) {a T : ℝ≥0} (haT : a ≤ T)
    (g : C(Set.Icc (a : ℝ) (T : ℝ), L2)) (t : Set.Icc (a : ℝ) (T : ℝ)) :
    h2ToL2 (h2TailIntegral η haT g t) = ∫ s : ℝ in (a : ℝ)..(t : ℝ),
      tailDerivativeIntegrand η (fun r => evolutionD1 η r.val r.property) haT g (t : ℝ) s :=
  project_h2TailIntegral η h2ToL2 _ (fun r => h2ToL2_evolutionD1ToH2 η r.val r.property) haT g t

theorem h2D1_h2TailIntegral (η : ℝ) {a T : ℝ≥0} (haT : a ≤ T)
    (g : C(Set.Icc (a : ℝ) (T : ℝ), L2)) (t : Set.Icc (a : ℝ) (T : ℝ)) :
    h2D1 (h2TailIntegral η haT g t) = ∫ s : ℝ in (a : ℝ)..(t : ℝ),
      tailDerivativeIntegrand η (fun r => evolutionD2 η r.val r.property) haT g (t : ℝ) s :=
  project_h2TailIntegral η h2D1 _ (fun r => h2D1_evolutionD1ToH2 η r.val r.property) haT g t

theorem h2D2_h2TailIntegral (η : ℝ) {a T : ℝ≥0} (haT : a ≤ T)
    (g : C(Set.Icc (a : ℝ) (T : ℝ), L2)) (t : Set.Icc (a : ℝ) (T : ℝ)) :
    h2D2 (h2TailIntegral η haT g t) = ∫ s : ℝ in (a : ℝ)..(t : ℝ),
      tailDerivativeIntegrand η (fun r => evolutionD3 η r.val r.property) haT g (t : ℝ) s :=
  project_h2TailIntegral η h2D2 _ (fun r => h2D2_evolutionD1ToH2 η r.val r.property) haT g t

theorem h2Jphys_h2TailIntegral (η : ℝ) {a T : ℝ≥0} (haT : a ≤ T)
    (g : C(Set.Icc (a : ℝ) (T : ℝ), L2)) (t : Set.Icc (a : ℝ) (T : ℝ)) :
    h2Jphys (h2TailIntegral η haT g t) =
      ∫ s : ℝ in (a : ℝ)..(t : ℝ), tailDerivativeIntegrand η
        (fun r => evolutionD1 η r.val r.property - evolutionD3 η r.val r.property)
        haT g (t : ℝ) s :=
  project_h2TailIntegral η h2Jphys _ (fun r f => by
    rw [h2Jphys_apply, h2ToL2_evolutionD1ToH2, h2D2_evolutionD1ToH2, sub_apply]) haT g t

theorem h2N2_h2TailIntegral_le (η : ℝ) {a T : ℝ≥0} (haT : a ≤ T)
    (g : C(Set.Icc (a : ℝ) (T : ℝ), L2)) (t : Set.Icc (a : ℝ) (T : ℝ)) :
    h2N2 (h2TailIntegral η haT g t) ≤ Real.exp (h2TailExponent η a T) *
      ((8 / 3 : ℝ) * ((t : ℝ) - (a : ℝ)) ^ (3 / 4 : ℝ) +
        32 * ((t : ℝ) - (a : ℝ)) ^ (1 / 4 : ℝ)) * ‖g‖ := by
  let ℓ : ℝ := (t : ℝ) - (a : ℝ)
  have hℓ : 0 ≤ ℓ := (h2TailLength_mem t).1
  have hI := intervalIntegrable_h2TailLagBase η haT g t
  have hJ : IntervalIntegrable (fun r => h2Jphys (h2TailLagBase η haT g (t : ℝ) r)) volume 0 ℓ :=
    ⟨h2Jphys.integrable_comp hI.1, h2Jphys.integrable_comp hI.2⟩
  calc
    h2N2 (h2TailIntegral η haT g t) =
        ‖∫ r : ℝ in 0..ℓ, h2Jphys (h2TailLagBase η haT g (t : ℝ) r)‖ := by
      rw [h2N2, h2TailIntegral_eq_lagIntegral, h2Jphys.intervalIntegral_comp_comm hI]
    _ ≤ ∫ r : ℝ in 0..ℓ, ‖h2Jphys (h2TailLagBase η haT g (t : ℝ) r)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hℓ
    _ ≤ ∫ r : ℝ in 0..ℓ, h2TailMajorant η g r :=
      intervalIntegral.integral_mono_on_of_le_Ioo hℓ hJ.norm
        (intervalIntegrable_h2TailMajorant η g 0 ℓ) fun r hr => by
          simpa only [h2TailLagBase_of_pos η haT g t r hr.1, h2N2] using
            h2N2_h2TailPositiveLag_le η haT g t ⟨r, hr.1⟩ hr.2.le
    _ = _ := by
      simp only [h2TailMajorant, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const_mul, integral_h2TailSingularKernel, ℓ]

end KS
