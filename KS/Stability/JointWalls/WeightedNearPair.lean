import KS.Stability.JointWalls.WeightedEndpoints
import KS.Stability.JointWalls.GridLifts
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Rewrite the actual near-cell commutator with its two true endpoint
lifts. The mother and child use the same physical ancestor at either end. -/
theorem joint_wall_weighted_near_pair (A B : C(ℝ,ℝ)) (Fc Fm : WallOp)
    (lc dc lm dm lc' dc' lm' dm' : ℝ) (hc : 0<dc) (hm : 0<dm) (hc' : 0<dc') (hm' : 0<dm')
    (hn : Ioc lc (lc+dc)⊆Ioc lm (lm+dm)) (hn' : Ioc lc' (lc'+dc')⊆Ioc lm' (lm'+dm'))
    (x y : CellL2) :
    let Ac := ancestorPhysical A lc dc
    let Bc := ancestorPhysical B lc' dc'
    let Am := ancestorPhysical A lm dm
    let Bm := ancestorPhysical B lm' dm'
    let Qin := wallCoordinateTransfer lc dc lm dm
    let Qout := wallCoordinateTransfer lc' dc' lm' dm'
    let f := ancestorExp Ac x
    let g := ancestorExp (-Bc) y
    inner ℝ (jointWallConjugatedFlow Ac Bc Fc x) y-
      inner ℝ (jointWallConjugatedFlow Am Bm Fm (Qin x)) (Qout y)=
        inner ℝ (Fc f) g-inner ℝ (Fm (Qin f)) (Qout g) := by
  intro Ac Bc Am Bm Qin Qout f g
  rw [joint_wall_conjugated_pair,joint_wall_conjugated_pair]
  have i := joint_wall_ancestor_lift A lc dc lm dm hc hm hn x
  have o := joint_wall_ancestor_lift (-B) lc' dc' lm' dm' hc' hm' hn' y
  change Qin f=ancestorExp Am (Qin x) at i
  change Qout g=ancestorExp (-Bm) (Qout y) at o
  rw [←i,←o]

theorem joint_wall_weighted_near_block (J : Set ℝ) (hm : MeasurableSet J)
    (Fm : WallOp) (p : CellL2) (child fee : ℝ) (hc : 0≤child) (hf : 0≤fee)
    (lift : ∀ g : CellL2,(∀ᵐ y ∂cellMeasure,y∉J → g y=0) →
      ∃ (Fc : WallOp) (x y : CellL2),‖Fc‖≤child ∧ ‖x‖=‖p‖ ∧ ‖y‖=‖g‖ ∧
        |inner ℝ (Fc x) y-inner ℝ (Fm p) g|≤fee*‖x‖*‖y‖) :
    ‖cellBlock J hm (Fm p)‖≤(child+fee)*‖p‖ := by
  apply cell_block_dual _ _ _ _ (mul_nonneg (add_nonneg hc hf) (norm_nonneg _))
  intro g hg
  obtain ⟨Fc,x,y,bound,hx,hy,err⟩ := lift g hg
  have held := (abs_real_inner_le_norm (Fc x) y).trans
    (mul_le_mul_of_nonneg_right ((Fc.le_opNorm x).trans (mul_le_mul_of_nonneg_right bound (norm_nonneg _))) (norm_nonneg _))
  rw [hx,hy] at err held
  have sum := abs_sub_le (inner ℝ (Fm p) g) (inner ℝ (Fc x) y) 0
  rw [sub_zero,sub_zero,abs_sub_comm] at sum
  linarith only [err,held,sum]
end KS.Stability