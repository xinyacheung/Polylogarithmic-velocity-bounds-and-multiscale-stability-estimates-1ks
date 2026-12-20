module

public import KS.Semigroup.EndpointSemigroup
public import KS.MildSolutions.MildUniqueness
import Mathlib.Tactic.Ring

/-! # Invertible time weights and conjugacy of the actual mild equation -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped NNReal Topology

namespace KS

def timeWeightLinearMap (η : ℝ) (T : ℝ≥0) : Trajectory T →ₗ[ℂ] Trajectory T where
  toFun u := ⟨fun t => Real.exp (-η * (t : ℝ)) • u t,
    (continuous_const.mul continuous_subtype_val).rexp.smul u.continuous⟩
  map_add' u v := ContinuousMap.ext (fun t => smul_add _ (u t) (v t))
  map_smul' c u := ContinuousMap.ext (fun t => smul_comm (Real.exp (-η * (t : ℝ))) c (u t))

theorem timeWeightLinearMap_apply (η : ℝ) (T : ℝ≥0) (u : Trajectory T) (t : TimeInterval T) :
    timeWeightLinearMap η T u t = Real.exp (-η * (t : ℝ)) • u t := rfl

theorem norm_timeWeightLinearMap_le (η : ℝ) (T : ℝ≥0) (u : Trajectory T) :
    ‖timeWeightLinearMap η T u‖ ≤ Real.exp (|η| * (T : ℝ)) * ‖u‖ := by
  apply ((timeWeightLinearMap η T u).norm_le
    (mul_nonneg (Real.exp_nonneg _) (norm_nonneg u))).mpr
  intro t
  rw [timeWeightLinearMap_apply, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul (Real.exp_le_exp.mpr (by
      simpa only [abs_neg] using mul_le_abs_mul_bound (-η) t T t.property.1 t.property.2))
    (norm_trajectory_apply_le T u t) (norm_nonneg _) (Real.exp_nonneg _)

def timeWeight (η : ℝ) (T : ℝ≥0) : Trajectory T →L[ℂ] Trajectory T :=
  (timeWeightLinearMap η T).mkContinuous (Real.exp (|η| * (T : ℝ)))
    (norm_timeWeightLinearMap_le η T)

theorem timeWeight_apply (η : ℝ) (T : ℝ≥0) (u : Trajectory T) (t : TimeInterval T) :
    timeWeight η T u t = Real.exp (-η * (t : ℝ)) • u t := rfl

theorem norm_timeWeight_le (η : ℝ) (T : ℝ≥0) :
    ‖timeWeight η T‖ ≤ Real.exp (|η| * (T : ℝ)) :=
  (timeWeightLinearMap η T).mkContinuous_norm_le (Real.exp_nonneg _)
    (norm_timeWeightLinearMap_le η T)

theorem timeWeight_neg_cancel (η : ℝ) (T : ℝ≥0) (u : Trajectory T) :
    timeWeight (-η) T (timeWeight η T u) = u := by
  apply ContinuousMap.ext
  intro t
  simp only [timeWeight_apply, smul_smul, ← Real.exp_add, neg_neg, neg_mul,
    add_neg_cancel, Real.exp_zero, one_smul]

theorem timeWeight_cancel_neg (η : ℝ) (T : ℝ≥0) (u : Trajectory T) :
    timeWeight η T (timeWeight (-η) T u) = u := by
  simpa only [neg_neg] using timeWeight_neg_cancel (-η) T u

def timeWeightEquiv (η : ℝ) (T : ℝ≥0) : Trajectory T ≃L[ℂ] Trajectory T :=
  ContinuousLinearEquiv.equivOfInverse (timeWeight η T) (timeWeight (-η) T)
    (timeWeight_neg_cancel η T) (timeWeight_cancel_neg η T)

theorem timeWeight_injective (η : ℝ) (T : ℝ≥0) : Function.Injective (timeWeight η T) :=
  (timeWeightEquiv η T).injective

theorem timeWeight_initial (η : ℝ) (T : ℝ≥0) (u : Trajectory T) :
    timeWeight η T u (initialTime T) = u (initialTime T) := by
  simp only [timeWeight_apply, initialTime, mul_zero, Real.exp_zero, one_smul]

theorem real_timeWeight (η : ℝ) (T : ℝ≥0) (u : Trajectory T) (hu : RealTrajectory T u) :
    RealTrajectory T (timeWeight η T u) :=
  fun t => (star_real_smul_L2 (Real.exp (-η * (t : ℝ))) (u t)).trans
    (congrArg (fun w : L2 => Real.exp (-η * (t : ℝ)) • w) (hu t))

theorem productL1_real_smul (c d : ℝ) (u v : L2) :
    productL1 (c • u) (d • v) = (c * d) • productL1 u v := by
  rw [productL1.map_smul_of_tower, smul_apply,
    (productL1 u).map_smul_of_tower, smul_smul]

theorem duhamel_weight_scalar (η t s : ℝ) :
    Real.exp (η * s) * (Real.exp (-η * (t - s)) *
      (Real.exp (-η * s) * Real.exp (-η * s))) = Real.exp (-η * t) := by
  simp only [← Real.exp_add]
  exact congrArg Real.exp (by ring)

theorem duhamelOriginalIntegrand_timeWeight (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (t : TimeInterval T) (s : ℝ) (hs : s ∈ Set.Ioo 0 (t : ℝ)) :
    duhamelOriginalIntegrand η T (timeWeight η T u) (timeWeight η T v) t s =
      Real.exp (-η * (t : ℝ)) • duhamelOriginalIntegrand 0 T u v t s := by
  rw [duhamelOriginalIntegrand_of_mem η T (timeWeight η T u) (timeWeight η T v)
      t s ⟨hs.1.le, hs.2.le.trans t.property.2⟩ hs.2,
    duhamelOriginalIntegrand_of_mem 0 T u v t s ⟨hs.1.le, hs.2.le.trans t.property.2⟩ hs.2]
  rw [timeWeight_apply, timeWeight_apply, productL1_real_smul, endpoint1_weight,
    ContinuousLinearMap.map_smul_of_tower]
  simp only [smul_smul, zero_mul, Real.exp_zero, mul_one]
  exact congrArg (fun c : ℝ => c • _) (duhamel_weight_scalar η t s)

theorem intervalIntegrable_duhamelTimeWeight_rhs (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (t : TimeInterval T) :
    IntervalIntegrable (fun s => Real.exp (-η * (t : ℝ)) •
      duhamelOriginalIntegrand 0 T u v t s) volume 0 (t : ℝ) :=
  (intervalIntegrable_duhamelOriginalIntegrand 0 T u v t).smul (Real.exp (-η * (t : ℝ)))

theorem duhamelValue_timeWeight (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (t : TimeInterval T) :
    duhamelValue η T (timeWeight η T u) (timeWeight η T v) t =
      Real.exp (-η * (t : ℝ)) • duhamelValue 0 T u v t := by
  rw [duhamelOriginalIntegral_congr η T (timeWeight η T u) (timeWeight η T v) t _
      (fun s hs => duhamelOriginalIntegrand_timeWeight η T u v t s hs),
    IntervalIntegrable.integral_smul _ (intervalIntegrable_duhamelOriginalIntegrand 0 T u v t),
    duhamelValue_eq_originalIntegral]

theorem duhamel_timeWeight (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) :
    duhamel η T (timeWeight η T u) (timeWeight η T v) = timeWeight η T (duhamel 0 T u v) :=
  ContinuousMap.ext (duhamelValue_timeWeight η T u v)

theorem linearTrajectory_timeWeight (η : ℝ) (T : ℝ≥0) (f : L2) :
    linearTrajectory η T f = timeWeight η T (linearTrajectory 0 T f) :=
  ContinuousMap.ext (fun t => evolution_weight η (timeNNReal t) f)

theorem mildMap_timeWeight (η : ℝ) (T : ℝ≥0) (f : L2) (u : Trajectory T) :
    mildMap η T f (timeWeight η T u) = timeWeight η T (mildMap 0 T f u) := by
  simp only [mildMap, linearTrajectory_timeWeight η T f, duhamel_timeWeight, map_sub]

theorem isWeightedMildSolution_timeWeight_iff (η : ℝ) (T : ℝ≥0) (f : L2) (u : Trajectory T) :
    IsWeightedMildSolution η T f (timeWeight η T u) ↔ IsWeightedMildSolution 0 T f u := by
  rw [isWeightedMildSolution_iff, isWeightedMildSolution_iff, mildMap_timeWeight,
    (timeWeight_injective η T).eq_iff]

theorem isWeightedMildSolution_iff_unweight (η : ℝ) (T : ℝ≥0) (f : L2) (u : Trajectory T) :
    IsWeightedMildSolution η T f u ↔ IsWeightedMildSolution 0 T f (timeWeight (-η) T u) := by
  simpa only [timeWeight_cancel_neg] using
    isWeightedMildSolution_timeWeight_iff η T f (timeWeight (-η) T u)

end KS
