import KS.Stability.PhysicalSpace.ActualSlopeTangent
open Filter Set
open scoped NNReal Topology
namespace KS.Stability

/-- Uniform at the fixed early time on a slope ball. The increase of
radius by one provides an open neighbourhood for the actual derivative. -/
theorem initial_slope_tangent_bound (T R : ℝ≥0) (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (hR : ‖h1D1 φ‖ ≤ (R:ℝ)) (g : realL2Space) :
    ‖slopeU φ hφ 0 T g‖ ≤ finiteMildLipschitzConstant T (R+1)*‖g‖ := by
  let f : realL2Space := ⟨h1D1 φ,h1D1_star_fixed φ hφ⟩
  let S := {v : realL2Space | ‖v‖ ≤ ((R+1:ℝ≥0):ℝ)}
  have hn : S ∈ 𝓝 f := by
    apply Filter.mem_of_superset (Metric.ball_mem_nhds f zero_lt_one)
    intro v hv
    have H := norm_add_le (v-f) f
    rw [sub_add_cancel] at H
    have hh : ‖v-f‖ < 1 := by simpa only [Metric.mem_ball,dist_eq_norm] using hv
    change ‖v‖ ≤ R.val+1
    change ‖f‖ ≤ R.val at hR
    linarith
  let L := finiteMildLipschitzConstant T (R+1)
  have hl : 0 ≤ L := zero_le_one.trans (one_le_finiteMildLipschitzConstant ..)
  have hLip : LipschitzOnWith (Real.toNNReal L) (slopeDataMap T) S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro v hv w hw
    rw [dist_eq_norm,dist_eq_norm,Real.coe_toNNReal _ hl]
    exact norm_finiteSlopeSolutionMap_sub_le T (R+1) _ _ hv hw
  have H := norm_fderiv_le_of_lipschitzOn ℝ hn hLip
  rw [(actual_slope_tangent φ hφ T).fderiv,Real.coe_toNNReal _ hl] at H
  exact ((slopeU φ hφ 0 T).le_opNorm g).trans (mul_le_mul_of_nonneg_right H (norm_nonneg _))

end KS.Stability