import KS.Stability.Clamped.DaviesTraceLimit

open Set MeasureTheory Filter
open scoped ENNReal NNReal
namespace KS.Stability

noncomputable def weightMul (w : ℝ → ℂ) (hw : MemLp w ∞ volume) : L2 →L[ℝ] L2 :=
  ((ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 (hw.toLp w)).restrictScalars ℝ

theorem weight_mul_ae (w : ℝ → ℂ) (hw : MemLp w ∞ volume) (p : L2) :
    (weightMul w hw p : ℝ → ℂ) =ᵐ[volume] fun x => w x*p x := by
  apply ((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (hw.toLp w) p).trans
  filter_upwards [hw.coeFn_toLp] with x hx
  change (hw.toLp w) x * p x = _
  rw [hx]

/-- A bounded truncated Davies exponential can be used without constructing
a support-preserving H¹ approximation of a sharp block. The two bounds on
the weight are evaluated only on the receiving and emitting cells. -/
theorem weighted_cell_decay {T : ℝ≥0} (U : realL2Space →L[ℝ] C(TimeInterval T,L2))
    (t : TimeInterval T) (w : ℝ → ℂ) (hw : MemLp w ∞ volume) (D A B : ℝ)
    (hD : 0 ≤ D) (hA : 0 ≤ A)
    (h : ∀ a, ‖weightMul w hw (U (realHeightTrace a) t)‖ ≤ D*‖weightMul w hw (h1ToL2 a.val)‖)
    (S J : Set ℝ) (hs : MeasurableSet S)
    (hl : ∀ᵐ x ∂volume, x ∈ S → 1 ≤ A*‖w x‖) (hu : ∀ᵐ x ∂volume, x ∈ J → ‖w x‖ ≤ B)
    (f : realL2Space) (hf : ∀ᵐ x ∂volume, x ∉ J → f.val x = 0) :
    ‖blockProjection S hs (U f t)‖ ≤ (A*D*B)*‖f‖ := by
  apply weighted_to_cell_bound U _ _ t D A B hD hA h S J hs _ _ f hf
  · intro p
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hl,block_projection_ae S hs p,weight_mul_ae w hw p] with x hx hS hwx
    rw [hS,hwx,norm_mul,← mul_assoc]
    by_cases hxs : x ∈ S
    · simpa only [Set.indicator_of_mem hxs,one_mul] using mul_le_mul_of_nonneg_right (hx hxs) (norm_nonneg (p x))
    · rw [Set.indicator_of_notMem hxs,norm_zero]
      positivity
  · intro g hg
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hu,hg,weight_mul_ae w hw g.val] with x hx hxs hwx
    change ‖weightMul w hw g.val x‖ ≤ B*‖g.val x‖
    rw [hwx,norm_mul]
    by_cases hj : x ∈ J
    · exact mul_le_mul_of_nonneg_right (hx hj) (norm_nonneg _)
    · rw [hxs hj,norm_zero,mul_zero,mul_zero]

end KS.Stability