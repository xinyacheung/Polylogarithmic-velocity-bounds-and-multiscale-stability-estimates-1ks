import KS.Stability.Estimates.ConservativeOperatorRestart
open scoped NNReal
namespace KS.Stability

/-- Exact error of the conservative tangent approximation to two actual
mild trajectories. The incoming tangent error is retained for restart. -/
theorem pair_tangent_error (T : ℝ≥0) (f g h : L2) (u v z : Trajectory T)
    (hu : IsWeightedMildSolution 0 T f u) (hv : IsWeightedMildSolution 0 T g v)
    (hz : z = slopeMap T u h z) :
    let d := v-u
    let e := d-z
    e = linearTrajectory 0 T (g-f-h) - linearizedSlopeDuhamel T u e - duhamel 0 T d d := by
  intro d e
  have H := mildMap_sub 0 T g f v u
  rw [(isWeightedMildSolution_iff ..).mp hu,(isWeightedMildSolution_iff ..).mp hv] at H
  have hb : duhamel 0 T v v-duhamel 0 T u u = linearizedSlopeDuhamel T u d+duhamel 0 T d d := by
    have H0 : v=u+d := by dsimp [d]; abel
    conv_lhs => rw [H0]
    simp only [map_add,add_apply,linearizedSlopeDuhamel,ContinuousLinearMap.flip_apply]
    abel
  rw [hb] at H
  change z=linearTrajectory 0 T h-linearizedSlopeDuhamel T u z at hz
  change v-u-z = _
  rw [linearTrajectory_sub,show e=d-z from rfl,map_sub]
  exact (congrArg₂ (· - ·) H hz).trans (by abel)

theorem pair_tangent_short (T : ℝ≥0) (f g h : L2) (u v z : Trajectory T)
    (hu : IsWeightedMildSolution 0 T f u) (hv : IsWeightedMildSolution 0 T g v)
    (hz : z = slopeMap T u h z) (hs : 2*duhamelBound 0 T*‖u‖ ≤ 1/2) :
    ‖v-u-z‖ ≤ 2*(linearTrajectoryBound 0 T*‖g-f-h‖+duhamelBound 0 T*‖v-u‖^2) := by
  let e := v-u-z
  have H := congrArg norm (pair_tangent_error T f g h u v z hu hv hz)
  have he : ‖e‖ ≤ (linearTrajectoryBound 0 T*‖g-f-h‖ + (2*duhamelBound 0 T*‖u‖)*‖e‖)
      + duhamelBound 0 T*‖v-u‖*‖v-u‖ := by
    refine H.le.trans ((norm_sub_le _ _).trans (add_le_add ?_ (norm_duhamel_le ..)))
    exact (norm_sub_le _ _).trans (add_le_add (norm_linearTrajectory_le ..) (norm_linearizedSlopeDuhamel ..))
  have hs' := mul_le_mul_of_nonneg_right hs (norm_nonneg e)
  change ‖e‖ ≤ _
  linarith only [he,hs']

end KS.Stability
