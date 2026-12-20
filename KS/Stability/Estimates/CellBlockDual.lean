import KS.Stability.PhysicalSpace.ActualNearBlockEndpoints
import KS.Stability.Clamped.FiniteBasis
open MeasureTheory Set Filter
open scoped ENNReal InnerProduct
namespace KS.Stability
noncomputable def cellBlock (S : Set ℝ) (hs : MeasurableSet S) (p : CellL2) : CellL2 :=
  ((Lp.memLp p).indicator hs.nullMeasurableSet).toLp (S.indicator (p : ℝ → ℝ))
theorem cell_block_ae (S : Set ℝ) (hs : MeasurableSet S) (p : CellL2) :
    (cellBlock S hs p : ℝ → ℝ) =ᵐ[cellMeasure] S.indicator (p : ℝ → ℝ) :=
  ((Lp.memLp p).indicator hs.nullMeasurableSet).coeFn_toLp
/-- Dualize a genuine child-minus-mother matrix-element estimate on the
receiver without selecting a pointwise kernel or postulating an operator. -/
theorem cell_block_dual (I : Set ℝ) (hi : MeasurableSet I) (p : CellL2) (C : ℝ) (hC : 0≤C)
    (h : ∀ g : CellL2,(∀ᵐ z ∂cellMeasure,z ∉ I → g z=0) → |inner ℝ p g|≤C*‖g‖) :
    ‖cellBlock I hi p‖≤C := by
  let g := cellBlock I hi p
  have H := cell_block_ae I hi p
  have hg : ∀ᵐ z ∂cellMeasure,z ∉ I → g z=0 := by
    filter_upwards [H] with z hz hI
    exact hz.trans (Set.indicator_of_notMem hI _)
  have he : inner ℝ p g=inner ℝ g g := by
    rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [H] with z hz
    change inner ℝ (p z) (g z)=inner ℝ (g z) (g z)
    change g z=I.indicator (p : ℝ → ℝ) z at hz
    by_cases hI : z ∈ I
    · rw [hz,Set.indicator_of_mem hI]
    · simp [hz,Set.indicator_of_notMem hI]
  have hc := h g hg
  rw [he,real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)] at hc
  by_cases hn : ‖g‖=0
  · exact hn.trans_le hC
  · exact (le_of_mul_le_mul_right (by simpa [pow_two] using hc) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)))
end KS.Stability
