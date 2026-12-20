import KS.Stability.Estimates.NestedChildPullback
import KS.Stability.JointWalls.WallMaterialCancellation

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

theorem mulC_commute (a b : C(ℝ,ℝ)) (p : CellL2) :
    cellMulC a (cellMulC b p)=cellMulC b (cellMulC a p) := by
  apply Lp.ext
  filter_upwards [cell_mulC_ae a (cellMulC b p),cell_mulC_ae b p,
    cell_mulC_ae b (cellMulC a p),cell_mulC_ae a p] with x h1 h2 h3 h4
  rw [h1,h2,h3,h4]
  ring

theorem mulC_smul_coeff (r : ℝ) (a : C(ℝ,ℝ)) (p : CellL2) :
    cellMulC (r • a) p=r • cellMulC a p := by
  apply Lp.ext
  filter_upwards [cell_mulC_ae (r • a) p,cell_mulC_ae a p,
    Lp.coeFn_smul r (cellMulC a p)] with x h1 h2 h3
  simp only [h1,h3,Pi.smul_apply,h2,ContinuousMap.smul_apply,smul_eq_mul]
  ring

/-- Full material cancellation before any estimate. The two constant
half-density rates and the relative-wall transport are both retained. -/
theorem nested_material_vector (χ χ1 bc bm : C(ℝ,ℝ))
    (δ kc km : ℝ) (p p1 : CellL2) :
    cellMulC χ (cellMulC bc p1+kc • p)
      -δ • cellMulC bm (cellMulC χ p1+cellMulC χ1 p)
      -km • cellMulC χ p
      +((km-kc) • cellMulC χ p+
        cellMulC (δ • bm-bc) (cellMulC χ p1+cellMulC χ1 p)) =
      -cellMulC bc (cellMulC χ1 p) := by
  simp only [map_add,map_smul,mulC_sub,mulC_smul_coeff]
  rw [mulC_commute χ bc p1]
  module

/-- Physical primal form after the genuine zero-trace integration by parts.
No assertion that the uncut mother restriction is clamped is made. -/
noncomputable def nestedPrimalPair (d : ℝ) (b : C(ℝ,ℝ)) (k : ℝ)
    (p p1 p2 q q1 q2 : CellL2) : ℝ :=
  -d⁻¹^4*inner ℝ p2 q2+d⁻¹^2*inner ℝ p1 q1+
    inner ℝ (cellMulC b p1+k • p) q

/-- All five shell slots on the same child reference interval. The mother
state may have nonzero traces there; only its cutoff is an admissible test. -/
theorem nested_common_child_shell (d δ kc km : ℝ)
    (χ χ1 χ2 bc bm : C(ℝ,ℝ)) (p p1 p2 q q1 q2 : CellL2) :
    nestedPrimalPair d bc kc p p1 p2
      (cellMulC χ q)
      (cellMulC χ q1+cellMulC χ1 q)
      (cellMulC χ q2+2 • cellMulC χ1 q1+cellMulC χ2 q)
    -(-d⁻¹^4*inner ℝ (cellMulC χ p2+2 • cellMulC χ1 p1+cellMulC χ2 p) q2
       +d⁻¹^2*inner ℝ (cellMulC χ p1+cellMulC χ1 p) q1
       +inner ℝ (δ • cellMulC bm (cellMulC χ p1+cellMulC χ1 p)+
           km • cellMulC χ p) q)
    +inner ℝ ((km-kc) • cellMulC χ p+
        cellMulC (δ • bm-bc) (cellMulC χ p1+cellMulC χ1 p)) q
    = -d⁻¹^4*inner ℝ p2 (2 • cellMulC χ1 q1+cellMulC χ2 q)
      +d⁻¹^4*inner ℝ (2 • cellMulC χ1 p1+cellMulC χ2 p) q2
      +d⁻¹^2*(inner ℝ p1 (cellMulC χ1 q)-inner ℝ (cellMulC χ1 p) q1)
      -inner ℝ (cellMulC bc (cellMulC χ1 p)) q := by
  have H := congrArg (fun f : CellL2 => inner ℝ f q)
    (nested_material_vector χ χ1 bc bm δ kc km p p1)
  simp only [inner_add_left,inner_sub_left,inner_neg_left,real_inner_smul_left,
    mulC_pair_swap] at H
  simp only [nestedPrimalPair,inner_add_right,inner_add_left,
    real_inner_smul_left,mulC_pair_swap]
  linarith

end KS.Stability
