import KS.Stability.Estimates.SmoothSlotLimit
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
theorem reverse_time_slot_integrable {μ : Measure ℝ} (c : ℕ → ℝ → C(ℝ,ℝ)) (g : ℝ → ℝ → ℝ)
    (K : ℝ) (x y : ℝ → CellL2) (hx : MemLp x 2 μ) (hy : MemLp y 2 μ)
    (hmeas : ∀ n,AEStronglyMeasurable (fun r => inner ℝ (x r) (cellMulC (c n r) (y r))) μ)
    (hb : ∀ n,∀ᵐ r ∂μ,∀ᵐ u ∂cellMeasure,|c n r u|≤K)
    (hc : ∀ᵐ r ∂μ,∀ᵐ u ∂cellMeasure,Tendsto (fun n => c n r u) atTop (𝓝 (g r u))) :
    Integrable (fun r => roughCellPair (g r) (x r) (y r)) μ := by
  have H := ae_all_iff.mpr hb
  have L : ∀ᵐ r ∂μ,Tendsto (fun n => inner ℝ (x r) (cellMulC (c n r) (y r))) atTop (𝓝 (roughCellPair (g r) (x r) (y r))) := by
    filter_upwards [H,hc] with r B C
    exact cell_pair_bounded_limit (fun n => c n r) (g r) K B C (x r) (y r)
  apply (memLp_one_iff_integrable.mp (hx.norm.fun_mul (r := 1) hy.norm) |>.const_mul K).mono'
    (aestronglyMeasurable_of_tendsto_ae atTop hmeas L)
  filter_upwards [H,L] with r B L
  apply le_of_tendsto L.norm
  apply Eventually.of_forall
  intro n
  have bound : ‖cellMulC (c n r) (y r)‖≤K*‖y r‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [B n,cell_mulC_ae (c n r) (y r)] with u h₁ h₂
    rw [h₂,norm_mul,Real.norm_eq_abs (c n r u)]
    exact mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)
  have H := (norm_inner_le_norm (𝕜 := ℝ) (x r) _).trans (mul_le_mul_of_nonneg_left bound (norm_nonneg _))
  exact H.trans_eq (by ring)


end KS.Stability
