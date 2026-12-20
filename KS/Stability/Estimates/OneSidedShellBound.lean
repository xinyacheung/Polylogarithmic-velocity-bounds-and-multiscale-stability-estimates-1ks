import KS.Stability.Estimates.NestedActualWallShell
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Each mother jet in the upper bound carries a shell derivative. The child
trajectory is never required to decay at the mother's exponential frequency. -/
theorem one_sided_shell_bound (c k : ℝ) (hc : 0≤c) (hk : 0≤k) (b x y : C(ℝ,ℝ))
    (p p1 p2 q q1 q2 : CellL2) :
    |-c*inner ℝ p2 ((2:ℝ) • cellMulC x q1+cellMulC y q) +
      c*inner ℝ ((2:ℝ) • cellMulC x p1+cellMulC y p) q2 +
      k*(inner ℝ p1 (cellMulC x q)-inner ℝ (cellMulC x p) q1) -
      inner ℝ (cellMulC b (cellMulC x p)) q| ≤
      c*(‖p2‖*(2*‖cellMulC x q1‖+‖cellMulC y q‖)) +
      c*(2*(‖p1‖*‖cellMulC x q2‖)+‖p‖*‖cellMulC y q2‖) +
      k*(‖p1‖*‖cellMulC x q‖+‖p‖*‖cellMulC x q1‖) +
      ‖cellMulC b p‖*‖cellMulC x q‖ := by
  let X := cellMulC x
  let Y := cellMulC y
  have H (u v : CellL2) : |inner ℝ u v|≤‖u‖*‖v‖ := by
    simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) u v
  have h1 : |inner ℝ p2 ((2:ℝ) • X q1+Y q)|≤‖p2‖*(2*‖X q1‖+‖Y q‖) := by
    apply (H _ _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)] using norm_add_le ((2:ℝ) • X q1) (Y q)
  have h2 : |inner ℝ ((2:ℝ) • X p1+Y p) q2|≤2*(‖p1‖*‖X q2‖)+‖p‖*‖Y q2‖ := by
    change |inner ℝ ((2:ℝ) • cellMulC x p1+cellMulC y p) q2|≤_
    rw [inner_add_left,real_inner_smul_left,wall_multiplier_pair,wall_multiplier_pair]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    exact add_le_add (mul_le_mul_of_nonneg_left (H _ _) (by norm_num)) (H _ _)
  have h3 : |inner ℝ p1 (X q)-inner ℝ (cellMulC x p) q1|≤‖p1‖*‖X q‖+‖p‖*‖X q1‖ := by
    rw [wall_multiplier_pair x p q1]
    exact (abs_sub _ _).trans (add_le_add (H _ _) (H _ _))
  have h4 : |inner ℝ (cellMulC b (X p)) q|≤‖cellMulC b p‖*‖X q‖ := by
    change |inner ℝ (cellMulC b (cellMulC x p)) q|≤_
    rw [mulC_commute b x p,wall_multiplier_pair]
    exact H _ _
  apply (abs_sub _ _).trans
  apply add_le_add _ h4
  apply (abs_add_le _ _).trans
  apply add_le_add _ ((abs_mul _ _).le.trans (by rw [abs_of_nonneg hk]; exact mul_le_mul_of_nonneg_left h3 hk))
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg hc]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 hc) (mul_le_mul_of_nonneg_left h2 hc)
end KS.Stability