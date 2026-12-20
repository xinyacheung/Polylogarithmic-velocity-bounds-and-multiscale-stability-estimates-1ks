module

public import KS.MildSolutions.DuhamelIntegral

/-!
# The actual weighted mild map on continuous L² trajectories

The negative sign comes from moving exp(ηt) ∂x(u²) to the right hand side of
u_t + (η + ∂xx + ∂xxxx)u + exp(ηt) ∂x(u²) = 0. This defines the mild map and
its estimates; it does not establish a fixed point or a mild/weak equivalence.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace KS

def mildMap (η : ℝ) (T : ℝ≥0) (f : L2) (u : Trajectory T) : Trajectory T :=
  linearTrajectory η T f - duhamel η T u u

theorem mildMap_initial (η : ℝ) (T : ℝ≥0) (f : L2) (u : Trajectory T) :
    mildMap η T f u (initialTime T) = f := by
  simp only [mildMap, ContinuousMap.sub_apply, linearTrajectory_initial, duhamel_initial, sub_zero]

theorem real_mildMap (η : ℝ) (T : ℝ≥0) (f : L2) (u : Trajectory T)
    (hf : star f = f) (hu : RealTrajectory T u) : RealTrajectory T (mildMap η T f u) := by
  intro t
  simp only [mildMap, ContinuousMap.sub_apply]
  simpa only [conjugationL2_apply, real_linearTrajectory η T f hf t, real_duhamel η T u u hu hu t]
    using conjugationL2.map_sub (linearTrajectory η T f t) (duhamel η T u u t)

theorem norm_mildMap_le (η : ℝ) (T : ℝ≥0) (f : L2) (u : Trajectory T) :
    ‖mildMap η T f u‖ ≤ linearTrajectoryBound η T * ‖f‖ + duhamelBound η T * ‖u‖ ^ 2 := by
  simpa only [mildMap, pow_two, mul_assoc] using
    (norm_sub_le (linearTrajectory η T f) (duhamel η T u u)).trans
      (add_le_add (norm_linearTrajectory_le η T f) (norm_duhamel_le η T u u))

theorem linearTrajectory_sub (η : ℝ) (T : ℝ≥0) (f g : L2) :
    linearTrajectory η T (f - g) = linearTrajectory η T f - linearTrajectory η T g :=
  (linearTrajectoryCLM η T).map_sub f g

theorem mildMap_sub (η : ℝ) (T : ℝ≥0) (f g : L2) (u v : Trajectory T) :
    mildMap η T f u - mildMap η T g v =
      linearTrajectory η T (f - g) - (duhamel η T u u - duhamel η T v v) := by
  exact (sub_sub_sub_comm (linearTrajectory η T f) (duhamel η T u u)
    (linearTrajectory η T g) (duhamel η T v v)).trans
      (congrArg (fun w => w - (duhamel η T u u - duhamel η T v v)) (linearTrajectory_sub η T f g).symm)

theorem norm_mildMap_sub_le (η : ℝ) (T : ℝ≥0) (f g : L2) (u v : Trajectory T) :
    ‖mildMap η T f u - mildMap η T g v‖ ≤
      linearTrajectoryBound η T * ‖f - g‖ + duhamelBound η T * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  rw [mildMap_sub]
  exact (norm_sub_le (linearTrajectory η T (f - g)) (duhamel η T u u - duhamel η T v v)).trans
    (add_le_add (norm_linearTrajectory_le η T (f - g)) (norm_duhamel_square_sub_le η T u v))

theorem mildMap_apply (η : ℝ) (T : ℝ≥0) (f : L2) (u : Trajectory T) (t : TimeInterval T) :
    mildMap η T f u t = evolution η (timeNNReal t) f -
      ∫ s : ℝ in 0..(t : ℝ), duhamelOriginalIntegrand η T u u t s := by
  simp only [mildMap, ContinuousMap.sub_apply, linearTrajectory_apply, duhamel_apply,
    duhamelTrajectory_apply, duhamelValue_eq_originalIntegral]

theorem continuous_mildMap (η : ℝ) (T : ℝ≥0) :
    Continuous (fun p : L2 × Trajectory T => mildMap η T p.1 p.2) :=
  ((linearTrajectoryCLM η T).continuous.comp continuous_fst).sub
    (((duhamel η T).continuous.comp continuous_snd).clm_apply continuous_snd)

end KS
