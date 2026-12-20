import KS.Stability.PhysicalSpace.LinearizedHeightMild

open scoped NNReal

namespace KS.Stability

/-- The actual mixed Duhamel term at the H² endpoint, using the same two
trajectories as the L² linearized slope. -/
noncomputable def linearizedSlopeDuhamelH2 (T : ℝ≥0) (u z : Trajectory T) : H2Trajectory T :=
  duhamelH2 0 T u z + duhamelH2 0 T z u

theorem h2ToL2_linearizedSlopeDuhamelH2 (T : ℝ≥0) (u z : Trajectory T) (t : TimeInterval T) :
    h2ToL2 (linearizedSlopeDuhamelH2 T u z t) = linearizedSlopeDuhamel T u z t := by
  simp only [linearizedSlopeDuhamelH2, linearizedSlopeDuhamel, ContinuousMap.add_apply,
    map_add, h2ToL2_duhamelH2_eq_originalIntegral, _root_.add_apply,
    ContinuousLinearMap.flip_apply, duhamel_apply, duhamelTrajectory_apply, duhamelValue_eq_originalIntegral]

/-- Every closed positive tail of the same constructed slope has a continuous
H² lift, hence the primitive gains two spatial derivatives there. -/
theorem linearizedSlope_mild_exists_H2_tail (T δ : ℝ≥0) (hδ : 0 < δ)
    (u z : Trajectory T) (f : L2)
    (hz : z = linearTrajectory 0 T f - linearizedSlopeDuhamel T u z) :
    ∃ Z : C(Set.Icc (δ : ℝ) (T : ℝ), H2), ∀ t,
      h2ToL2 (Z t) = z (includeTimeIntervalFrom δ T t) := by
  refine ⟨linearH2TrajectoryFrom 0 δ T hδ f -
    (linearizedSlopeDuhamelH2 T u z).comp (includeTimeIntervalFrom δ T), ?_⟩
  intro t
  simpa only [ContinuousMap.sub_apply, ContinuousMap.comp_apply, map_sub,
    h2ToL2_linearH2TrajectoryFrom, h2ToL2_linearizedSlopeDuhamelH2, linearTrajectory_apply]
    using (congrArg (fun z : Trajectory T => z (includeTimeIntervalFrom δ T t)) hz).symm


end KS.Stability

