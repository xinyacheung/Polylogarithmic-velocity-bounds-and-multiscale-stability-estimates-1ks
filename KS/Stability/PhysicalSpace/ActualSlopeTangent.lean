import KS.Stability.Estimates.PairTangentGrid
open Filter Asymptotics
open scoped NNReal Topology
namespace KS.Stability

noncomputable def slopeDataMap (T : ℝ≥0) (g : realL2Space) : Trajectory T :=
  finiteSlopeSolutionMap T ⟨g.val,g.property⟩

theorem actual_slope_tangent (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (T : ℝ≥0) :
    let f : realL2Space := ⟨h1D1 φ,h1D1_star_fixed φ hφ⟩
    HasFDerivAt (slopeDataMap T) (slopeU φ hφ 0 T) f := by
  intro f
  let u := shiftedKSHeightSlope φ hφ 0 T
  have he : u=slopeDataMap T f := by
    apply ContinuousMap.ext
    intro t
    change h1D1 (globalHeight φ hφ (0+timeNNReal t)) = globalSolution _ _ _
    rw [zero_add,globalHeight_slope]
  have hu : IsWeightedMildSolution 0 T f.val u := he ▸ globalSolution_isWeightedMildSolution f.val f.property T
  obtain ⟨δ,hδ,_,hstep⟩ := exists_uniform_physical_linearized_step φ hφ T
  obtain ⟨C,hC,H⟩ := pair_tangent_grid T f.val u hu δ hδ (by
    intro a b hab hb
    have hu' : shiftTrajectory hab u=shiftedKSHeightSlope φ hφ a b := by
      apply ContinuousMap.ext
      intro t
      change h1D1 (globalHeight φ hφ (0+(a+timeNNReal t))) = _
      rw [zero_add]
      rfl
    rw [hu']
    exact hstep a ((le_add_of_nonneg_right (zero_le : 0 ≤ b)).trans hab) b hb)
  let R : ℝ≥0 := ⟨‖f‖+1,by positivity⟩
  let L := finiteMildLipschitzConstant T R
  let K := C*L^2
  have hK : 0 ≤ K := mul_nonneg hC (sq_nonneg _)
  rw [hasFDerivAt_iff_isLittleO,isLittleO_iff]
  intro ε hε
  have hnear (r : ℝ) (hr : 0 < r) : ∀ᶠ g : realL2Space in 𝓝 f, ‖g-f‖ < r := by
    filter_upwards [Metric.ball_mem_nhds f hr] with g hg
    exact (dist_eq_norm g f) ▸ (Metric.mem_ball.mp hg)
  filter_upwards [hnear 1 zero_lt_one,hnear (ε/(K+1)) (div_pos hε (by linarith))] with g hg hεg
  let z := slopeU φ hφ 0 T (g-f)
  have hz : z=slopeMap T u (g.val-f.val) z := ((conservative_operator φ hφ 0 T).choose_spec (g-f)).2 z |>.mpr rfl
  have hh := H g.val (slopeDataMap T g) z (globalSolution_isWeightedMildSolution g.val g.property T) hz
  have hsize : ‖g.val‖ ≤ (R:ℝ) := by
    change ‖g‖ ≤ ‖f‖+1
    have HA := norm_add_le (g-f) f
    rw [sub_add_cancel] at HA
    linarith
  have hdiff : ‖slopeDataMap T g-u‖ ≤ L*‖g-f‖ := by
    rw [he]
    exact norm_finiteSlopeSolutionMap_sub_le T R _ _ hsize (le_add_of_nonneg_right zero_le_one)
  have h := hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdiff 2) hC)
  have hε' := (lt_div_iff₀ (show 0 < K+1 by linarith)).mp hεg
  have hb : K*‖g-f‖ ≤ ε := by linarith only [hε',norm_nonneg (g-f)]
  change ‖slopeDataMap T g-slopeDataMap T f-z‖ ≤ ε*‖g-f‖
  rw [← he]
  exact h.trans (by calc C*(L*‖g-f‖)^2 = (K*‖g-f‖)*‖g-f‖ := by dsimp [K]; ring
                         _ ≤ _ := mul_le_mul_of_nonneg_right hb (norm_nonneg _))

end KS.Stability