import KS.Stability.PhysicalSpace.LinearizedHeightFiniteSlope
import KS.MildSolutions.Pasting

open MeasureTheory
open scoped NNReal
namespace KS.Stability

/-- Restart for each mixed conservative Duhamel term, for arbitrary
continuous L² trajectories and every subwindow of the physical time interval. -/
theorem mixed_restart {a b T : ℝ≥0} (hab : a+b ≤ T) (u v : Trajectory T)
    (r : TimeInterval b) :
    duhamel 0 T u v (shiftTime hab r) =
      evolution 0 (timeNNReal r) (duhamel 0 T u v (shiftTime hab (initialTime b))) +
      duhamel 0 b (shiftTrajectory hab u) (shiftTrajectory hab v) r := by
  let t := shiftTime hab r
  let t₀ := shiftTime hab (initialTime b)
  have ht := shiftTime_initial_le hab r
  have H := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_duhamelOriginal_subinterval 0 T u v t 0 t₀ le_rfl t₀.property.1 ht)
    (intervalIntegrable_duhamelOriginal_subinterval 0 T u v t t₀ t t₀.property.1 ht le_rfl)
  have he := evolution_duhamel_history 0 T u v t₀ t ht
  rw [elapsedTime_shiftTime] at he
  change duhamelValue 0 T u v t = evolution 0 (timeNNReal r) (duhamelValue 0 T u v t₀) +
    duhamelValue 0 b (shiftTrajectory hab u) (shiftTrajectory hab v) r
  rw [he,duhamelValue_eq_originalIntegral,← H]
  congr 1
  simpa only [t₀,shiftTime_initial_coe,t,zero_mul,Real.exp_zero,one_smul,
    duhamelValue_eq_originalIntegral] using integral_duhamel_shift hab 0 u v r

noncomputable def slopeMap (T : ℝ≥0) (u : Trajectory T) (f : L2) (z : Trajectory T) :=
  linearTrajectory 0 T f-linearizedSlopeDuhamel T u z

theorem slope_map_shift {a b T : ℝ≥0} (hab : a+b ≤ T) (u z : Trajectory T) (f : L2) (r : TimeInterval b) :
    slopeMap T u f z (shiftTime hab r) =
    slopeMap b (shiftTrajectory hab u) (slopeMap T u f z (shiftTime hab (initialTime b)))
      (shiftTrajectory hab z) r := by
  have he := evolution_linearTrajectory_elapsed 0 T f _ _ (shiftTime_initial_le hab r)
  rw [elapsedTime_shiftTime] at he
  let t := shiftTime hab r
  let t₀ := shiftTime hab (initialTime b)
  change linearTrajectory 0 T f t - (duhamel 0 T u z t + duhamel 0 T z u t) =
    evolution 0 (timeNNReal r) (linearTrajectory 0 T f t₀-(duhamel 0 T u z t₀+duhamel 0 T z u t₀)) -
      (duhamel 0 b (shiftTrajectory hab u) (shiftTrajectory hab z) r+
       duhamel 0 b (shiftTrajectory hab z) (shiftTrajectory hab u) r)
  dsimp only [t,t₀]
  rw [map_sub,map_add,he,mixed_restart hab u z,mixed_restart hab z u]
  abel

theorem slope_map_prefix {a T : ℝ≥0} (ha : a ≤ T) (u z : Trajectory T) (f : L2) :
    prefixRestrict ha (slopeMap T u f z) =
      slopeMap a (prefixRestrict ha u) f (prefixRestrict ha z) := by
  have addP (x y : Trajectory T) : prefixRestrict ha (x+y) = prefixRestrict ha x+prefixRestrict ha y := rfl
  simp only [slopeMap,linearizedSlopeDuhamel,prefixRestrict_sub,prefixRestrict_linearTrajectory,
    add_apply,ContinuousLinearMap.flip_apply,addP,prefixRestrict_duhamel]

end KS.Stability
