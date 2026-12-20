module

public import KS.Semigroup.EndpointContinuity
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc

/-! # Actual continuous L² trajectories on a compact time interval -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped NNReal Topology

namespace KS

abbrev TimeInterval (T : ℝ≥0) := Set.Icc (0 : ℝ) (T : ℝ)
abbrev Trajectory (T : ℝ≥0) := C(TimeInterval T, L2)

def initialTime (T : ℝ≥0) : TimeInterval T := ⟨0, le_rfl, T.property⟩

instance timeIntervalNonempty (T : ℝ≥0) : Nonempty (TimeInterval T) := ⟨initialTime T⟩

theorem trajectory_complete (T : ℝ≥0) : CompleteSpace (Trajectory T) := inferInstance

theorem norm_trajectory_apply_le (T : ℝ≥0) (u : Trajectory T) (t : TimeInterval T) :
    ‖u t‖ ≤ ‖u‖ := u.norm_coe_le_norm t

def trajectoryExtend (T : ℝ≥0) (u : Trajectory T) : ℝ → L2 :=
  u ∘ Set.projIcc 0 (T : ℝ) T.property

theorem continuous_trajectoryExtend (T : ℝ≥0) (u : Trajectory T) :
    Continuous (trajectoryExtend T u) := u.continuous.comp continuous_projIcc

theorem trajectoryExtend_of_mem (T : ℝ≥0) (u : Trajectory T) (s : ℝ)
    (hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ)) : trajectoryExtend T u s = u ⟨s, hs⟩ := by
  exact congrArg u (Set.projIcc_of_mem (a := (0 : ℝ)) (b := (T : ℝ)) T.property hs)

theorem norm_trajectoryExtend_le (T : ℝ≥0) (u : Trajectory T) (s : ℝ) :
    ‖trajectoryExtend T u s‖ ≤ ‖u‖ := u.norm_coe_le_norm _

theorem trajectoryExtend_add (T : ℝ≥0) (u v : Trajectory T) (s : ℝ) :
    trajectoryExtend T (u + v) s = trajectoryExtend T u s + trajectoryExtend T v s := rfl

theorem trajectoryExtend_smul (T : ℝ≥0) (c : ℂ) (u : Trajectory T) (s : ℝ) :
    trajectoryExtend T (c • u) s = c • trajectoryExtend T u s := rfl

def RealTrajectory (T : ℝ≥0) (u : Trajectory T) : Prop := ∀ t, star (u t) = u t

theorem star_trajectoryExtend (T : ℝ≥0) (u : Trajectory T) (hu : RealTrajectory T u) (s : ℝ) :
    star (trajectoryExtend T u s) = trajectoryExtend T u s := hu _

def timeNNReal {T : ℝ≥0} (t : TimeInterval T) : ℝ≥0 := ⟨t.val, t.property.1⟩

theorem continuous_timeNNReal (T : ℝ≥0) : Continuous (@timeNNReal T) :=
  continuous_subtype_val.subtype_mk _

def linearTrajectory (η : ℝ) (T : ℝ≥0) (f : L2) : Trajectory T :=
  ⟨fun t => evolution η (timeNNReal t) f,
    (continuous_evolution η f).comp (continuous_timeNNReal T)⟩

theorem linearTrajectory_apply (η : ℝ) (T : ℝ≥0) (f : L2) (t : TimeInterval T) :
    linearTrajectory η T f t = evolution η (timeNNReal t) f := rfl

theorem linearTrajectory_initial (η : ℝ) (T : ℝ≥0) (f : L2) :
    linearTrajectory η T f (initialTime T) = f := evolution_zero_apply η f

def linearTrajectoryBound (η : ℝ) (T : ℝ≥0) : ℝ := Real.exp (|1 / 4 - η| * (T : ℝ))

theorem linearTrajectoryBound_pos (η : ℝ) (T : ℝ≥0) : 0 < linearTrajectoryBound η T :=
  Real.exp_pos _

theorem norm_linearTrajectory_apply_le (η : ℝ) (T : ℝ≥0) (f : L2) (t : TimeInterval T) :
    ‖linearTrajectory η T f t‖ ≤ linearTrajectoryBound η T * ‖f‖ :=
  (norm_evolution_apply_le η (timeNNReal t) f).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_right (le_abs_self _) t.property.1).trans
        (mul_le_mul_of_nonneg_left t.property.2 (abs_nonneg _)))) (norm_nonneg f))

theorem norm_linearTrajectory_le (η : ℝ) (T : ℝ≥0) (f : L2) :
    ‖linearTrajectory η T f‖ ≤ linearTrajectoryBound η T * ‖f‖ :=
  ((linearTrajectory η T f).norm_le
    (mul_nonneg (linearTrajectoryBound_pos η T).le (norm_nonneg f))).mpr
      (norm_linearTrajectory_apply_le η T f)

theorem linearTrajectory_add (η : ℝ) (T : ℝ≥0) (f g : L2) :
    linearTrajectory η T (f + g) = linearTrajectory η T f + linearTrajectory η T g :=
  ContinuousMap.ext (fun t => (evolution η (timeNNReal t)).map_add f g)

theorem linearTrajectory_smul (η : ℝ) (T : ℝ≥0) (c : ℂ) (f : L2) :
    linearTrajectory η T (c • f) = c • linearTrajectory η T f :=
  ContinuousMap.ext (fun t => (evolution η (timeNNReal t)).map_smul c f)

theorem real_linearTrajectory (η : ℝ) (T : ℝ≥0) (f : L2) (hf : star f = f) :
    RealTrajectory T (linearTrajectory η T f) := fun t => evolution_star_fixed η (timeNNReal t) f hf

def linearTrajectoryCLM (η : ℝ) (T : ℝ≥0) : L2 →L[ℂ] Trajectory T :=
  LinearMap.mkContinuous
    { toFun := linearTrajectory η T
      map_add' := linearTrajectory_add η T
      map_smul' := linearTrajectory_smul η T }
    (linearTrajectoryBound η T) (norm_linearTrajectory_le η T)

theorem linearTrajectoryCLM_apply (η : ℝ) (T : ℝ≥0) (f : L2) :
    linearTrajectoryCLM η T f = linearTrajectory η T f := rfl

theorem realTrajectory_iff_ae_im_eq_zero (T : ℝ≥0) (u : Trajectory T) :
    RealTrajectory T u ↔ ∀ t, ∀ᵐ x : ℝ, (u t x).im = 0 :=
  forall_congr' (fun t => star_eq_self_iff_ae_im_eq_zero (u t))

end KS
