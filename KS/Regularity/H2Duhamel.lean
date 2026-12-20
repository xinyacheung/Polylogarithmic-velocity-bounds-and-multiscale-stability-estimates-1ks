module

public import KS.Regularity.H2DuhamelIntegrand
public import KS.MildSolutions.DuhamelIntegral

/-! # Projection and physical norm estimates for the H² Duhamel trajectory -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped NNReal ENNReal

namespace KS

theorem h2ToL2_duhamelH2PositiveLag (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (t : TimeInterval T) (r : {r : ℝ // 0 < r}) :
    h2ToL2 (duhamelH2PositiveLag η T u v t r) = duhamelPositiveLag η T u v t r :=
  ((h2ToL2.restrictScalars ℝ).map_smul _ _).trans (by
    simp only [ContinuousLinearMap.coe_restrictScalars', h2ToL2_endpoint1H2, duhamelPositiveLag])

theorem h2ToL2_duhamelH2LagBase (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (t : TimeInterval T) (r : ℝ) :
    h2ToL2 (duhamelH2LagBase η T u v t r) = duhamelLagBase η T u v t r :=
  (lt_or_ge (0 : ℝ) r).elim
    (fun hr => by
      rw [duhamelH2LagBase_of_pos η T u v t r hr, h2ToL2_duhamelH2PositiveLag,
        duhamelLagBase_of_pos η T u v t r hr])
    (fun hr => by
      rw [duhamelH2LagBase_of_nonpos η T u v t r hr, map_zero,
        duhamelLagBase_of_nonpos η T u v t r hr])

theorem h2ToL2_duhamelH2LagIntegrand (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (t : TimeInterval T) (r : ℝ) :
    h2ToL2 (duhamelH2LagIntegrand η T u v t r) = duhamelLagIntegrand η T u v t r :=
  (le_or_gt r (t : ℝ)).elim
    (fun hr => by
      rw [duhamelH2LagIntegrand_of_le η T u v t r hr, h2ToL2_duhamelH2LagBase,
        duhamelLagIntegrand_of_le η T u v t r hr])
    (fun hr => by
      rw [duhamelH2LagIntegrand_of_lt η T u v t r hr, map_zero,
        duhamelLagIntegrand_of_lt η T u v t r hr])

theorem h2ToL2_duhamelH2Value (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) (t : TimeInterval T) :
    h2ToL2 (duhamelH2Value η T u v t) = duhamelValue η T u v t :=
  (h2ToL2.intervalIntegral_comp_comm (intervalIntegrable_duhamelH2LagIntegrand η T u v t)).symm.trans
    (intervalIntegral.integral_congr fun r _ => h2ToL2_duhamelH2LagIntegrand η T u v t r)

theorem duhamelH2Value_eq_lagIntegral (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) (t : TimeInterval T) :
    duhamelH2Value η T u v t = ∫ r : ℝ in 0..(t : ℝ), duhamelH2LagBase η T u v t r :=
  intervalIntegral.integral_indicator (a₁ := (0 : ℝ)) (a₂ := (t : ℝ)) (a₃ := (T : ℝ)) t.property

theorem intervalIntegrable_duhamelH2LagBase (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (t : TimeInterval T) : IntervalIntegrable (duhamelH2LagBase η T u v t) volume 0 (t : ℝ) :=
  ((intervalIntegrable_duhamelH2LagIntegrand η T u v t).mono_set
    (Set.uIcc_subset_uIcc_left (Set.Icc_subset_uIcc t.property))).congr_ae
    (ae_restrict_of_forall_mem measurableSet_uIoc fun r hr =>
      duhamelH2LagIntegrand_of_le η T u v t r
        ((Set.uIoc_of_le (a := (0 : ℝ)) (b := (t : ℝ)) t.property.1 ▸ hr).2))

theorem duhamelH2Value_initial (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) :
    duhamelH2Value η T u v (initialTime T) = 0 :=
  (duhamelH2Value_eq_lagIntegral η T u v (initialTime T)).trans intervalIntegral.integral_same

/-- The bound uses the actual weighted kernel on the shorter interval `[0,t]`. -/
theorem h2N2_duhamelH2Value_le (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) (t : TimeInterval T)
    (B : ℝ≥0) (htB : timeNNReal t ≤ B) :
    h2N2 (duhamelH2Value η T u v t) ≤ h2EndpointTimeBound η B * (‖u‖ * ‖v‖) :=
  have hI := intervalIntegrable_duhamelH2LagBase η T u v t
  have hJ : IntervalIntegrable (fun r => h2Jphys (duhamelH2LagBase η T u v t r))
      volume 0 (t : ℝ) := ⟨h2Jphys.integrable_comp hI.1, h2Jphys.integrable_comp hI.2⟩
  calc
    h2N2 (duhamelH2Value η T u v t) =
        ‖∫ r : ℝ in 0..(t : ℝ), h2Jphys (duhamelH2LagBase η T u v t r)‖ := by
      rw [h2N2, duhamelH2Value_eq_lagIntegral, h2Jphys.intervalIntegral_comp_comm hI]
    _ ≤ ∫ r : ℝ in 0..(t : ℝ), ‖h2Jphys (duhamelH2LagBase η T u v t r)‖ :=
      intervalIntegral.norm_integral_le_integral_norm t.property.1
    _ ≤ ∫ r : ℝ in 0..(t : ℝ), h2WeightedEndpointKernel η (t : ℝ) r * (‖u‖ * ‖v‖) :=
      intervalIntegral.integral_mono_on_of_le_Ioo t.property.1 hJ.norm
        ((intervalIntegrable_h2WeightedEndpointKernel η (t : ℝ) 0 (t : ℝ)).mul_const _) fun r hr => by
          simpa only [duhamelH2LagBase_of_pos η T u v t r hr.1, h2N2] using
            h2N2_duhamelH2PositiveLag_le_weighted η T u v t ⟨r, hr.1⟩
    _ = (∫ r : ℝ in 0..(t : ℝ), h2WeightedEndpointKernel η (t : ℝ) r) * (‖u‖ * ‖v‖) :=
      intervalIntegral.integral_mul_const _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (integral_h2WeightedEndpointKernel_le η B (timeNNReal t) htB)
      (mul_nonneg (norm_nonneg u) (norm_nonneg v))

abbrev H2Trajectory (T : ℝ≥0) := C(TimeInterval T, H2)

def duhamelH2 (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) : H2Trajectory T :=
  ⟨duhamelH2Value η T u v, continuous_duhamelH2Value η T u v⟩

theorem duhamelH2_apply (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) (t : TimeInterval T) :
    duhamelH2 η T u v t = duhamelH2Value η T u v t := rfl

theorem duhamelH2_initial (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) :
    duhamelH2 η T u v (initialTime T) = 0 :=
  duhamelH2Value_initial η T u v

theorem h2ToL2_duhamelH2 (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) (t : TimeInterval T) :
    h2ToL2 (duhamelH2 η T u v t) = duhamel η T u v t := by
  rw [duhamelH2_apply, h2ToL2_duhamelH2Value, duhamel_apply, duhamelTrajectory_apply]

theorem h2ToL2_duhamelH2_eq_originalIntegral (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (t : TimeInterval T) :
    h2ToL2 (duhamelH2 η T u v t) = ∫ s : ℝ in 0..(t : ℝ), duhamelOriginalIntegrand η T u v t s :=
  (h2ToL2_duhamelH2Value η T u v t).trans (duhamelValue_eq_originalIntegral η T u v t)

theorem h2N2_duhamelH2_le (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) (t : TimeInterval T) :
    h2N2 (duhamelH2 η T u v t) ≤ h2EndpointTimeBound η (timeNNReal t) * (‖u‖ * ‖v‖) :=
  h2N2_duhamelH2Value_le η T u v t (timeNNReal t) le_rfl

theorem h2N2_duhamelH2_le_on (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) (t : TimeInterval T) :
    h2N2 (duhamelH2 η T u v t) ≤ h2EndpointTimeBound η T * (‖u‖ * ‖v‖) :=
  h2N2_duhamelH2Value_le η T u v t T t.property.2

end KS
