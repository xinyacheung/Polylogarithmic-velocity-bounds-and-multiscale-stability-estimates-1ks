module

public import KS.MildSolutions.DuhamelIntegrand

/-! # The original Duhamel integral, endpoint independence, and its actual norm bound -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology
attribute [local instance] Classical.propDecidable

namespace KS

/-- Original integration variable s; the lag zero convention belongs only to this integrand. -/
def duhamelOriginalIntegrand (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (t : TimeInterval T) (s : ℝ) : L2 := duhamelLagBase η T u v t ((t : ℝ) - s)

theorem duhamelValue_eq_originalIntegral (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) (t : TimeInterval T) :
    duhamelValue η T u v t = ∫ s : ℝ in 0..(t : ℝ), duhamelOriginalIntegrand η T u v t s := by
  rw [duhamelValue_eq_lagIntegral]
  simpa only [duhamelOriginalIntegrand, sub_self, sub_zero] using
    (intervalIntegral.integral_comp_sub_left (duhamelLagBase η T u v t) (t : ℝ)
      (a := (0 : ℝ)) (b := (t : ℝ))).symm

theorem intervalIntegrable_duhamelLagBase (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (t : TimeInterval T) : IntervalIntegrable (duhamelLagBase η T u v t) volume 0 (t : ℝ) := by
  apply ((intervalIntegrable_duhamelLagIntegrand η T u v t).mono_set
    (Set.uIcc_subset_uIcc_left (Set.Icc_subset_uIcc t.property))).congr_ae
  apply ae_restrict_of_forall_mem measurableSet_uIoc
  exact fun r hr => duhamelLagIntegrand_of_le η T u v t r
    ((Set.uIoc_of_le (a := (0 : ℝ)) (b := (t : ℝ)) t.property.1 ▸ hr).2)

theorem intervalIntegrable_duhamelOriginalIntegrand (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (t : TimeInterval T) : IntervalIntegrable (duhamelOriginalIntegrand η T u v t) volume 0 (t : ℝ) := by
  change IntervalIntegrable (fun s => duhamelLagBase η T u v t ((t : ℝ) - s)) volume 0 (t : ℝ)
  simpa only [sub_self, sub_zero] using
    ((intervalIntegrable_duhamelLagBase η T u v t).comp_sub_left (t : ℝ)).symm

theorem duhamelOriginalIntegrand_of_mem (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (t : TimeInterval T) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ)) (hst : s < (t : ℝ)) :
    duhamelOriginalIntegrand η T u v t s = Real.exp (η * s) •
      endpoint1 η (positiveTimeOfReal ⟨(t : ℝ) - s, sub_pos.mpr hst⟩).val
        (positiveTimeOfReal ⟨(t : ℝ) - s, sub_pos.mpr hst⟩).property
        (productL1 (u ⟨s, hs⟩) (v ⟨s, hs⟩)) := by
  rw [duhamelOriginalIntegrand, duhamelLagBase_of_pos η T u v t _ (sub_pos.mpr hst)]
  simp only [duhamelPositiveLag, sub_sub_cancel, trajectoryExtend_of_mem T u s hs,
    trajectoryExtend_of_mem T v s hs]

theorem duhamelOriginalIntegrand_terminal (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (t : TimeInterval T) : duhamelOriginalIntegrand η T u v t (t : ℝ) = 0 := by
  simpa only [duhamelOriginalIntegrand, sub_self] using
    duhamelLagBase_of_nonpos η T u v t 0 le_rfl

/-- Any replacement at the endpoints or outside the integration interval has the same integral. -/
theorem duhamelOriginalIntegral_congr (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (t : TimeInterval T) (g : ℝ → L2)
    (hg : Set.EqOn (duhamelOriginalIntegrand η T u v t) g (Set.Ioo 0 (t : ℝ))) :
    duhamelValue η T u v t = ∫ s : ℝ in 0..(t : ℝ), g s :=
  (duhamelValue_eq_originalIntegral η T u v t).trans
    (intervalIntegral.integral_congr_Ioo_of_le t.property.1 hg)

theorem intervalIntegrable_duhamelOriginal_congr (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (t : TimeInterval T) (g : ℝ → L2)
    (hg : Set.EqOn (duhamelOriginalIntegrand η T u v t) g (Set.Ioo 0 (t : ℝ))) :
    IntervalIntegrable g volume 0 (t : ℝ) := by
  apply (intervalIntegrable_duhamelOriginalIntegrand η T u v t).congr_uIoo
  simpa only [Set.uIoo_of_le (a := (0 : ℝ)) (b := (t : ℝ)) t.property.1] using hg

def duhamelExtensionIntegrand (η : ℝ) (t : ℝ) (u v : ℝ → L2) (s : ℝ) : L2 :=
  if h : s < t then Real.exp (η * s) •
    endpoint1 η (positiveTimeOfReal ⟨t - s, sub_pos.mpr h⟩).val
      (positiveTimeOfReal ⟨t - s, sub_pos.mpr h⟩).property (productL1 (u s) (v s)) else 0

theorem duhamelOriginalIntegrand_eq_extension (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (t : TimeInterval T) (u' v' : ℝ → L2)
    (hu : ∀ s : TimeInterval T, u' s = u s) (hv : ∀ s : TimeInterval T, v' s = v s) :
    Set.EqOn (duhamelOriginalIntegrand η T u v t)
      (duhamelExtensionIntegrand η (t : ℝ) u' v') (Set.Ioo 0 (t : ℝ)) := by
  intro s hs
  rw [duhamelOriginalIntegrand_of_mem η T u v t s ⟨hs.1.le, hs.2.le.trans t.property.2⟩ hs.2,
    duhamelExtensionIntegrand, dite_eq_left hs.2, hu ⟨s, hs.1.le, hs.2.le.trans t.property.2⟩,
    hv ⟨s, hs.1.le, hs.2.le.trans t.property.2⟩]

theorem duhamelValue_eq_extensionIntegral (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (t : TimeInterval T) (u' v' : ℝ → L2)
    (hu : ∀ s : TimeInterval T, u' s = u s) (hv : ∀ s : TimeInterval T, v' s = v s) :
    duhamelValue η T u v t = ∫ s : ℝ in 0..(t : ℝ), duhamelExtensionIntegrand η (t : ℝ) u' v' s :=
  duhamelOriginalIntegral_congr η T u v t _ (duhamelOriginalIntegrand_eq_extension η T u v t u' v' hu hv)

theorem intervalIntegrable_duhamelExtensionIntegrand (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (t : TimeInterval T) (u' v' : ℝ → L2)
    (hu : ∀ s : TimeInterval T, u' s = u s) (hv : ∀ s : TimeInterval T, v' s = v s) :
    IntervalIntegrable (duhamelExtensionIntegrand η (t : ℝ) u' v') volume 0 (t : ℝ) :=
  intervalIntegrable_duhamelOriginal_congr η T u v t _
    (duhamelOriginalIntegrand_eq_extension η T u v t u' v' hu hv)

theorem integral_duhamelMajorant (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) :
    (∫ r : ℝ in 0..(T : ℝ), duhamelMajorant η T u v r) = duhamelBound η T * ‖u‖ * ‖v‖ := by
  simp only [duhamelMajorant, intervalIntegral.integral_const_mul, integral_singularPower]
  simp only [duhamelBound, mul_assoc, mul_left_comm, mul_comm]

theorem norm_duhamelValue_le (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) (t : TimeInterval T) :
    ‖duhamelValue η T u v t‖ ≤ duhamelBound η T * ‖u‖ * ‖v‖ := by
  rw [← integral_duhamelMajorant]
  exact intervalIntegral.norm_integral_le_of_norm_le T.property
    (Eventually.of_forall fun r hr => norm_duhamelLagIntegrand_le η T u v t r hr.1)
    (intervalIntegrable_duhamelMajorant η T u v)

theorem norm_duhamelTrajectory_le (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) :
    ‖duhamelTrajectory η T u v‖ ≤ duhamelBound η T * ‖u‖ * ‖v‖ :=
  ((duhamelTrajectory η T u v).norm_le
    (mul_nonneg (mul_nonneg (duhamelBound_nonneg η T) (norm_nonneg u)) (norm_nonneg v))).mpr
      (norm_duhamelValue_le η T u v)

theorem duhamelPositiveLag_add_left (η : ℝ) (T : ℝ≥0) (u₁ u₂ v : Trajectory T)
    (t : TimeInterval T) (r : {r : ℝ // 0 < r}) :
    duhamelPositiveLag η T (u₁ + u₂) v t r =
      duhamelPositiveLag η T u₁ v t r + duhamelPositiveLag η T u₂ v t r := by
  simp only [duhamelPositiveLag, trajectoryExtend_add, map_add, add_apply, smul_add]

theorem duhamelPositiveLag_add_right (η : ℝ) (T : ℝ≥0) (u v₁ v₂ : Trajectory T)
    (t : TimeInterval T) (r : {r : ℝ // 0 < r}) :
    duhamelPositiveLag η T u (v₁ + v₂) t r =
      duhamelPositiveLag η T u v₁ t r + duhamelPositiveLag η T u v₂ t r := by
  simp only [duhamelPositiveLag, trajectoryExtend_add, map_add, smul_add]

theorem duhamelPositiveLag_smul_left (η : ℝ) (T : ℝ≥0) (c : ℂ) (u v : Trajectory T)
    (t : TimeInterval T) (r : {r : ℝ // 0 < r}) :
    duhamelPositiveLag η T (c • u) v t r = c • duhamelPositiveLag η T u v t r := by
  simp only [duhamelPositiveLag, trajectoryExtend_smul, map_smul, smul_apply, smul_comm (Real.exp _) c]

theorem duhamelPositiveLag_smul_right (η : ℝ) (T : ℝ≥0) (c : ℂ) (u v : Trajectory T)
    (t : TimeInterval T) (r : {r : ℝ // 0 < r}) :
    duhamelPositiveLag η T u (c • v) t r = c • duhamelPositiveLag η T u v t r := by
  simp only [duhamelPositiveLag, trajectoryExtend_smul, map_smul, smul_comm (Real.exp _) c]

theorem duhamelLagIntegrand_add_left (η : ℝ) (T : ℝ≥0) (u₁ u₂ v : Trajectory T)
    (t : TimeInterval T) (r : ℝ) :
    duhamelLagIntegrand η T (u₁ + u₂) v t r =
      duhamelLagIntegrand η T u₁ v t r + duhamelLagIntegrand η T u₂ v t r := by
  by_cases h : r ≤ (t : ℝ)
  · simp only [duhamelLagIntegrand_of_le η T _ _ t r h, duhamelLagBase]
    split_ifs with hr
    · exact duhamelPositiveLag_add_left η T u₁ u₂ v t ⟨r, hr⟩
    · exact (zero_add _).symm
  · simp only [duhamelLagIntegrand_of_lt η T _ _ t r (lt_of_not_ge h), add_zero]

theorem duhamelLagIntegrand_add_right (η : ℝ) (T : ℝ≥0) (u v₁ v₂ : Trajectory T)
    (t : TimeInterval T) (r : ℝ) :
    duhamelLagIntegrand η T u (v₁ + v₂) t r =
      duhamelLagIntegrand η T u v₁ t r + duhamelLagIntegrand η T u v₂ t r := by
  simp only [duhamelLagIntegrand, Set.indicator, duhamelLagBase]
  split_ifs
  all_goals simp only [duhamelPositiveLag_add_right, add_zero]

theorem duhamelLagIntegrand_smul_left (η : ℝ) (T : ℝ≥0) (c : ℂ) (u v : Trajectory T)
    (t : TimeInterval T) (r : ℝ) :
    duhamelLagIntegrand η T (c • u) v t r = c • duhamelLagIntegrand η T u v t r := by
  simp only [duhamelLagIntegrand, Set.indicator, duhamelLagBase]
  split_ifs
  all_goals simp only [duhamelPositiveLag_smul_left, smul_zero]

theorem duhamelLagIntegrand_smul_right (η : ℝ) (T : ℝ≥0) (c : ℂ) (u v : Trajectory T)
    (t : TimeInterval T) (r : ℝ) :
    duhamelLagIntegrand η T u (c • v) t r = c • duhamelLagIntegrand η T u v t r := by
  simp only [duhamelLagIntegrand, Set.indicator, duhamelLagBase]
  split_ifs
  all_goals simp only [duhamelPositiveLag_smul_right, smul_zero]

theorem duhamelTrajectory_add_left (η : ℝ) (T : ℝ≥0) (u₁ u₂ v : Trajectory T) :
    duhamelTrajectory η T (u₁ + u₂) v = duhamelTrajectory η T u₁ v + duhamelTrajectory η T u₂ v := by
  apply ContinuousMap.ext
  intro t
  simp only [ContinuousMap.add_apply, duhamelTrajectory_apply, duhamelValue,
    duhamelLagIntegrand_add_left, intervalIntegral.integral_add
      (intervalIntegrable_duhamelLagIntegrand η T u₁ v t) (intervalIntegrable_duhamelLagIntegrand η T u₂ v t)]

theorem duhamelTrajectory_add_right (η : ℝ) (T : ℝ≥0) (u v₁ v₂ : Trajectory T) :
    duhamelTrajectory η T u (v₁ + v₂) = duhamelTrajectory η T u v₁ + duhamelTrajectory η T u v₂ := by
  apply ContinuousMap.ext
  intro t
  simp only [ContinuousMap.add_apply, duhamelTrajectory_apply, duhamelValue,
    duhamelLagIntegrand_add_right, intervalIntegral.integral_add
      (intervalIntegrable_duhamelLagIntegrand η T u v₁ t) (intervalIntegrable_duhamelLagIntegrand η T u v₂ t)]

theorem duhamelTrajectory_smul_left (η : ℝ) (T : ℝ≥0) (c : ℂ) (u v : Trajectory T) :
    duhamelTrajectory η T (c • u) v = c • duhamelTrajectory η T u v := by
  apply ContinuousMap.ext
  intro t
  simp only [ContinuousMap.smul_apply, duhamelTrajectory_apply, duhamelValue,
    duhamelLagIntegrand_smul_left, intervalIntegral.integral_smul]

theorem duhamelTrajectory_smul_right (η : ℝ) (T : ℝ≥0) (c : ℂ) (u v : Trajectory T) :
    duhamelTrajectory η T u (c • v) = c • duhamelTrajectory η T u v := by
  apply ContinuousMap.ext
  intro t
  simp only [ContinuousMap.smul_apply, duhamelTrajectory_apply, duhamelValue,
    duhamelLagIntegrand_smul_right, intervalIntegral.integral_smul]

/-- The actual integrated complex bilinear operator on the Banach trajectory space. -/
def duhamel (η : ℝ) (T : ℝ≥0) : Trajectory T →L[ℂ] Trajectory T →L[ℂ] Trajectory T :=
  LinearMap.mkContinuous₂
    { toFun := fun u =>
        { toFun := duhamelTrajectory η T u
          map_add' := duhamelTrajectory_add_right η T u
          map_smul' := fun c v => duhamelTrajectory_smul_right η T c u v }
      map_add' := fun u₁ u₂ => LinearMap.ext (duhamelTrajectory_add_left η T u₁ u₂)
      map_smul' := fun c u => LinearMap.ext (duhamelTrajectory_smul_left η T c u) }
    (duhamelBound η T) (norm_duhamelTrajectory_le η T)

theorem duhamel_apply (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) :
    duhamel η T u v = duhamelTrajectory η T u v := rfl

theorem norm_duhamel_le (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) :
    ‖duhamel η T u v‖ ≤ duhamelBound η T * ‖u‖ * ‖v‖ := norm_duhamelTrajectory_le η T u v

theorem continuous_duhamel (η : ℝ) (T : ℝ≥0) :
    Continuous (fun p : Trajectory T × Trajectory T => duhamel η T p.1 p.2) :=
  (duhamel η T).continuous.comp continuous_fst |>.clm_apply continuous_snd

theorem duhamel_initial (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) :
    duhamel η T u v (initialTime T) = 0 := duhamelValue_initial η T u v

theorem duhamel_square_sub (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) :
    duhamel η T u u - duhamel η T v v = duhamel η T (u - v) u + duhamel η T v (u - v) := by
  simp only [map_sub, sub_apply, sub_add_sub_cancel]

theorem norm_duhamel_square_sub_le (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) :
    ‖duhamel η T u u - duhamel η T v v‖ ≤ duhamelBound η T * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  rw [duhamel_square_sub]
  simpa only [mul_add, add_mul, mul_assoc, mul_left_comm, mul_comm] using
    (norm_add_le (duhamel η T (u - v) u) (duhamel η T v (u - v))).trans
      (add_le_add (norm_duhamel_le η T (u - v) u) (norm_duhamel_le η T v (u - v)))

theorem star_real_smul_L2 (c : ℝ) (f : L2) : star (c • f) = c • star f := by
  simpa only [conjugationL2_apply] using conjugationL2.map_smul c f

theorem star_duhamelPositiveLag (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (hu : RealTrajectory T u) (hv : RealTrajectory T v)
    (t : TimeInterval T) (r : {r : ℝ // 0 < r}) :
    star (duhamelPositiveLag η T u v t r) = duhamelPositiveLag η T u v t r := by
  simp only [duhamelPositiveLag, star_real_smul_L2, star_endpoint1, star_productL1,
    star_trajectoryExtend T u hu, star_trajectoryExtend T v hv]

theorem star_duhamelLagIntegrand (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (hu : RealTrajectory T u) (hv : RealTrajectory T v) (t : TimeInterval T) (r : ℝ) :
    star (duhamelLagIntegrand η T u v t r) = duhamelLagIntegrand η T u v t r := by
  simp only [duhamelLagIntegrand, Set.indicator, duhamelLagBase]
  split_ifs
  all_goals simp only [star_duhamelPositiveLag η T u v hu hv, ← conjugationL2_apply, map_zero]

theorem real_duhamel (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (hu : RealTrajectory T u) (hv : RealTrajectory T v) : RealTrajectory T (duhamel η T u v) := by
  intro t
  change star (∫ r : ℝ in 0..(T : ℝ), duhamelLagIntegrand η T u v t r) =
    ∫ r : ℝ in 0..(T : ℝ), duhamelLagIntegrand η T u v t r
  simpa only [conjugationL2_apply, star_duhamelLagIntegrand η T u v hu hv] using
    (conjugationL2.intervalIntegral_comp_comm (intervalIntegrable_duhamelLagIntegrand η T u v t)).symm

end KS
