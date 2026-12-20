module

public import KS.MildSolutions.IntegralRestart

/-! # Actual time translation, with its nonautonomous exponential factor -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped NNReal Topology

namespace KS

def shiftTime {a b T : ℝ≥0} (hab : a + b ≤ T) :
    C(TimeInterval b, TimeInterval T) :=
  ⟨fun r => ⟨(a : ℝ) + r.val, add_nonneg a.property r.property.1,
    (add_le_add (le_refl (a : ℝ)) r.property.2).trans hab⟩,
    (continuous_const.add continuous_subtype_val).subtype_mk _⟩

def shiftTrajectory {a b T : ℝ≥0} (hab : a + b ≤ T) (u : Trajectory T) : Trajectory b :=
  u.comp (shiftTime hab)

theorem shiftTrajectory_apply {a b T : ℝ≥0} (hab : a + b ≤ T) (u : Trajectory T)
    (r : TimeInterval b) : shiftTrajectory hab u r = u (shiftTime hab r) := rfl

theorem shiftTime_initial_le {a b T : ℝ≥0} (hab : a + b ≤ T) (r : TimeInterval b) :
    ((shiftTime hab (initialTime b)) : ℝ) ≤ (shiftTime hab r : ℝ) :=
  add_le_add (le_refl (a : ℝ)) r.property.1

theorem elapsedTime_shiftTime {a b T : ℝ≥0} (hab : a + b ≤ T) (r : TimeInterval b) :
    elapsedTime (shiftTime hab (initialTime b)) (shiftTime hab r)
      (shiftTime_initial_le hab r) = timeNNReal r :=
  Subtype.ext (by simp [elapsedTime, shiftTime, initialTime, timeNNReal])

theorem duhamelOriginalIntegrand_shift {a b T : ℝ≥0} (hab : a + b ≤ T)
    (η : ℝ) (u v : Trajectory T) (r : TimeInterval b) (q : ℝ)
    (hq : q ∈ Set.Ioo 0 (r : ℝ)) :
    duhamelOriginalIntegrand η T u v (shiftTime hab r) ((a : ℝ) + q) =
      Real.exp (η * (a : ℝ)) • duhamelOriginalIntegrand η b
        (shiftTrajectory hab u) (shiftTrajectory hab v) r q := by
  rw [duhamelOriginalIntegrand_of_mem η T u v (shiftTime hab r) ((a : ℝ) + q)
    ⟨add_nonneg a.property hq.1.le,
      (add_le_add (le_refl (a : ℝ)) (hq.2.le.trans r.property.2)).trans hab⟩
    (add_lt_add_of_le_of_lt (le_refl (a : ℝ)) hq.2),
    duhamelOriginalIntegrand_of_mem η b (shiftTrajectory hab u) (shiftTrajectory hab v)
      r q ⟨hq.1.le, hq.2.le.trans r.property.2⟩ hq.2]
  have htime : (positiveTimeOfReal ⟨(shiftTime hab r : ℝ) - ((a : ℝ) + q),
      sub_pos.mpr (add_lt_add_of_le_of_lt (le_refl (a : ℝ)) hq.2)⟩).val =
      (positiveTimeOfReal ⟨(r : ℝ) - q, sub_pos.mpr hq.2⟩).val :=
    Subtype.ext (by simp [shiftTime, positiveTimeOfReal])
  simp only [htime]
  simp only [shiftTrajectory_apply, shiftTime, ContinuousMap.coe_mk,
    mul_add, Real.exp_add, mul_smul]

theorem intervalIntegrable_duhamelTranslated {a b T : ℝ≥0} (hab : a + b ≤ T)
    (η : ℝ) (u v : Trajectory T) (r : TimeInterval b) :
    IntervalIntegrable (fun q => duhamelOriginalIntegrand η T u v
      (shiftTime hab r) ((a : ℝ) + q)) volume 0 (r : ℝ) := by
  simpa only [shiftTime, ContinuousMap.coe_mk, sub_self, add_sub_cancel_left] using
    (intervalIntegrable_duhamelOriginal_subinterval η T u v (shiftTime hab r)
      a (shiftTime hab r) a.property (le_add_of_nonneg_right r.property.1) le_rfl).comp_add_left
      (a : ℝ)

theorem intervalIntegrable_duhamelShifted {a b T : ℝ≥0} (hab : a + b ≤ T)
    (η : ℝ) (u v : Trajectory T) (r : TimeInterval b) :
    IntervalIntegrable (fun q => Real.exp (η * (a : ℝ)) • duhamelOriginalIntegrand η b
      (shiftTrajectory hab u) (shiftTrajectory hab v) r q) volume 0 (r : ℝ) :=
  (intervalIntegrable_duhamelOriginalIntegrand η b
    (shiftTrajectory hab u) (shiftTrajectory hab v) r).smul (Real.exp (η * (a : ℝ)))

theorem integral_duhamel_shift {a b T : ℝ≥0} (hab : a + b ≤ T)
    (η : ℝ) (u v : Trajectory T) (r : TimeInterval b) :
    (∫ s : ℝ in (a : ℝ)..(shiftTime hab r : ℝ),
      duhamelOriginalIntegrand η T u v (shiftTime hab r) s) =
    ∫ q : ℝ in 0..(r : ℝ), Real.exp (η * (a : ℝ)) • duhamelOriginalIntegrand η b
      (shiftTrajectory hab u) (shiftTrajectory hab v) r q := by
  calc
    _ = ∫ q : ℝ in 0..(r : ℝ),
        duhamelOriginalIntegrand η T u v (shiftTime hab r) ((a : ℝ) + q) := by
      simpa only [shiftTime, ContinuousMap.coe_mk, add_zero] using
        (intervalIntegral.integral_comp_add_left
          (duhamelOriginalIntegrand η T u v (shiftTime hab r)) (a : ℝ)
          (a := 0) (b := (r : ℝ))).symm
    _ = _ := intervalIntegral.integral_congr_Ioo_of_le r.property.1
      (fun q hq => duhamelOriginalIntegrand_shift hab η u v r q hq)

theorem shiftTime_initial_coe {a b T : ℝ≥0} (hab : a + b ≤ T) :
    (shiftTime hab (initialTime b) : ℝ) = (a : ℝ) := add_zero (a : ℝ)

theorem duhamelShifted_of_mem (η : ℝ) (a b : ℝ≥0) (u v : Trajectory b)
    (r : TimeInterval b) (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) (b : ℝ)) (hqr : q < r) :
    Real.exp (η * (a : ℝ)) • duhamelOriginalIntegrand η b u v r q =
      Real.exp (η * ((a : ℝ) + q)) •
        endpoint1 η (positiveTimeOfReal ⟨(r : ℝ) - q, sub_pos.mpr hqr⟩).val
          (positiveTimeOfReal ⟨(r : ℝ) - q, sub_pos.mpr hqr⟩).property
          (productL1 (u ⟨q, hq⟩) (v ⟨q, hq⟩)) := by
  rw [duhamelOriginalIntegrand_of_mem η b u v r q hq hqr,
    smul_smul, ← Real.exp_add, ← mul_add]

theorem mildMap_shift_identity {a b T : ℝ≥0} (hab : a + b ≤ T)
    (η : ℝ) (f : L2) (u : Trajectory T) (r : TimeInterval b) :
    mildMap η T f u (shiftTime hab r) =
      evolution η (timeNNReal r) (mildMap η T f u (shiftTime hab (initialTime b))) -
      ∫ q : ℝ in 0..(r : ℝ), Real.exp (η * (a : ℝ)) • duhamelOriginalIntegrand η b
        (shiftTrajectory hab u) (shiftTrajectory hab u) r q := by
  simpa only [elapsedTime_shiftTime, shiftTime_initial_coe, integral_duhamel_shift] using
    mildMap_restart_identity η T f u (shiftTime hab (initialTime b))
      (shiftTime hab r) (shiftTime_initial_le hab r)

theorem IsWeightedMildSolution.shift_formula {a b T : ℝ≥0} (hab : a + b ≤ T)
    (η : ℝ) (f : L2) (u : Trajectory T) (hu : IsWeightedMildSolution η T f u)
    (r : TimeInterval b) :
    shiftTrajectory hab u r = evolution η (timeNNReal r)
      (shiftTrajectory hab u (initialTime b)) -
      ∫ q : ℝ in 0..(r : ℝ), Real.exp (η * (a : ℝ)) • duhamelOriginalIntegrand η b
        (shiftTrajectory hab u) (shiftTrajectory hab u) r q := by
  simpa only [(isWeightedMildSolution_iff η T f u).mp hu, shiftTrajectory_apply] using
    mildMap_shift_identity hab η f u r

theorem IsWeightedMildSolution.shift_zero {a b T : ℝ≥0} (hab : a + b ≤ T)
    (f : L2) (u : Trajectory T) (hu : IsWeightedMildSolution 0 T f u) :
    IsWeightedMildSolution 0 b (u (shiftTime hab (initialTime b))) (shiftTrajectory hab u) := by
  intro r
  simpa only [zero_mul, Real.exp_zero, one_smul, shiftTrajectory_apply] using
    hu.shift_formula hab 0 f u r

end KS
