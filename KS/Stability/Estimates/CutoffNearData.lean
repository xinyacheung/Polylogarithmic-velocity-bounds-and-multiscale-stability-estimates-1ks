import KS.Stability.PhysicalSpace.ActualNearBlockEndpoints
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Checking the spatial plateau only on the designated data block suffices,
also for rough L² initial and terminal tests. -/
theorem cutoff_on_near_data (q : C(ℝ,ℝ)) (I : Set ℝ)
    (hq : ∀ x ∈ I,q x=1) (f : CellL2)
    (hf : ∀ᵐ x ∂cellMeasure,x ∉ I → f x=0) : cellMulC q f=f := by
  apply Lp.ext
  filter_upwards [cell_mulC_ae q f,hf] with x hx h
  rw [hx]
  by_cases hi : x ∈ I
  · rw [hq x hi,one_mul]
  · rw [h hi,mul_zero]
end KS.Stability