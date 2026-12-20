import KS.Stability.Estimates.MotherShellWeight
import KS.Stability.Estimates.NestedPhysicalIsometry
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}
theorem forward_nested_multiplier (D : NestedWallFamily T) (t : TimeInterval T)
    (a : C(ℝ,ℝ)) (p : CellL2) :
    let b := wallPullbackCoeff (D.childLeft t) (D.childWidth t) (D.motherLeft t) (D.motherWidth t) a
    cellMulC a (D.forward t p)=D.forward t (cellMulC b p) := by
  intro b
  apply ext_inner_right ℝ
  intro g
  have H := nested_pullback_multiplier _ _ _ _ (D.child_pos t) (D.mother_pos t) (D.nested t) a g
  change D.reverse t (cellMulC a g)=cellMulC b (D.reverse t g) at H
  calc
    _ = inner ℝ (D.forward t p) (cellMulC a g) := wall_multiplier_pair _ _ _
    _ = inner ℝ p (D.reverse t (cellMulC a g)) := (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
    _ = inner ℝ p (cellMulC b (D.reverse t g)) := congrArg (fun z => inner ℝ p z) H
    _ = inner ℝ (cellMulC b p) (D.reverse t g) := (wall_multiplier_pair _ _ _).symm
    _ = _ := ContinuousLinearMap.adjoint_inner_right _ _ _

/-- Only the receiving block enters the cost of the terminal mother tilt.
The coefficient may be large anywhere outside the projected data. -/
theorem receiver_terminal_weight (D : NestedWallFamily T) (t : TimeInterval T)
    (a : C(ℝ,ℝ)) (I : Set ℝ) (g : CellL2) (M : ℝ) (_hM : 0≤M)
    (hs : ∀ᵐ z ∂cellMeasure,z ∉ I → g z=0)
    (h : ∀ z ∈ I,|a ((D.childLeft t+D.childWidth t*z-D.motherLeft t)/D.motherWidth t)|≤M) :
    ‖cellMulC a (D.forward t g)‖≤M*‖g‖ := by
  let b := wallPullbackCoeff (D.childLeft t) (D.childWidth t) (D.motherLeft t) (D.motherWidth t) a
  have hb : ‖cellMulC b g‖≤M*‖g‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [cell_mulC_ae b g,hs] with z hz hg
    rw [hz,norm_mul]
    by_cases hi : z ∈ I
    · exact mul_le_mul_of_nonneg_right (h z hi) (norm_nonneg _)
    · rw [hg hi,norm_zero,mul_zero,mul_zero]
  rw [forward_nested_multiplier D t a g]
  exact (D.forward_bound t _).trans hb
end KS.Stability
