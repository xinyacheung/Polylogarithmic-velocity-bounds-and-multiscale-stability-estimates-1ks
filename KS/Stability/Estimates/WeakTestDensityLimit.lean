import KS.Stability.PhysicalSpace.ActualSpatialTestRows
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- The limiting coefficient may be an a.e. second derivative. This
formula uses a scalar integral against the two actual L² columns. -/
noncomputable def roughCellPair (c : ℝ → ℝ) (x y : CellL2) : ℝ :=
  ∫ u,c u*(x u*y u) ∂cellMeasure
theorem cell_pair_as_rough_pair (c : C(ℝ,ℝ)) (x y : CellL2) :
    inner ℝ x (cellMulC c y)=roughCellPair c x y := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cell_mulC_ae c y] with u hu
  rw [Real.inner_apply,hu]
  ring
theorem cell_pair_bounded_limit (c : ℕ → C(ℝ,ℝ)) (g : ℝ → ℝ) (K : ℝ)
    (hb : ∀ n,∀ᵐ u ∂cellMeasure,|c n u|≤K)
    (hc : ∀ᵐ u ∂cellMeasure,Tendsto (fun n => c n u) atTop (𝓝 (g u))) (x y : CellL2) :
    Tendsto (fun n => inner ℝ x (cellMulC (c n) y)) atTop (𝓝 (roughCellPair g x y)) := by
  simp_rw [cell_pair_as_rough_pair]
  unfold roughCellPair
  have hxy := memLp_one_iff_integrable.mp ((Lp.memLp x).fun_mul (r := 1) (Lp.memLp y))
  apply tendsto_integral_of_dominated_convergence (fun u => K*‖x u*y u‖)
  · intro n
    exact (c n).continuous.aestronglyMeasurable.mul hxy.aestronglyMeasurable
  · exact hxy.norm.const_mul K
  · intro n
    filter_upwards [hb n] with u hu
    rw [norm_mul,Real.norm_eq_abs (c n u)]
    exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
  · filter_upwards [hc] with u hu
    exact hu.mul_const _
theorem time_cell_pair_bounded_limit {μ : Measure ℝ} (c : ℕ → ℝ → C(ℝ,ℝ)) (g : ℝ → ℝ → ℝ)
    (K : ℝ) (x y : ℝ → CellL2) (hx : MemLp x 2 μ) (hy : MemLp y 2 μ)
    (hmeas : ∀ n,AEStronglyMeasurable (fun r => inner ℝ (x r) (cellMulC (c n r) (y r))) μ)
    (hb : ∀ n,∀ᵐ r ∂μ,∀ᵐ u ∂cellMeasure,|c n r u|≤K)
    (hc : ∀ᵐ r ∂μ,∀ᵐ u ∂cellMeasure,Tendsto (fun n => c n r u) atTop (𝓝 (g r u))) :
    Tendsto (fun n => ∫ r,inner ℝ (x r) (cellMulC (c n r) (y r)) ∂μ)
      atTop (𝓝 (∫ r,roughCellPair (g r) (x r) (y r) ∂μ)) := by
  have hxy := memLp_one_iff_integrable.mp (hx.norm.fun_mul (r := 1) hy.norm)
  apply tendsto_integral_of_dominated_convergence (fun r => K*(‖x r‖*‖y r‖)) hmeas (hxy.const_mul K)
  · intro n
    filter_upwards [hb n] with r hr
    have bound : ‖cellMulC (c n r) (y r)‖≤K*‖y r‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [hr,cell_mulC_ae (c n r) (y r)] with u h₁ h₂
      rw [h₂,norm_mul,Real.norm_eq_abs (c n r u)]
      exact mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)
    have H := (norm_inner_le_norm (𝕜 := ℝ) (x r) _).trans (mul_le_mul_of_nonneg_left bound (norm_nonneg _))
    exact H.trans_eq (by ring)
  · filter_upwards [ae_all_iff.mpr hb,hc] with r h₁ h₂
    exact cell_pair_bounded_limit (fun n => c n r) (g r) K h₁ h₂ (x r) (y r)
end KS.Stability