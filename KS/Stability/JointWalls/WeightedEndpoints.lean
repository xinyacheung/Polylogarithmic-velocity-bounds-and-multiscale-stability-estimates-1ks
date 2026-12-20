import KS.Stability.JointWalls.CanonicalSteps
import KS.Stability.Clamped.ReverseAncestorPhysical
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
theorem joint_wall_ancestor_symmetric (B : C(ℝ,ℝ)) (x y : CellL2) :
    inner ℝ (ancestorExp B x) y=inner ℝ x (ancestorExp B y) := by
  have inv : ancestorExp (-B) (ancestorExp B y)=y := by
    simpa only [neg_neg] using ancestor_exp_inverse (-B) y
  simpa only [inv] using ancestor_exp_opposite_inner B x (ancestorExp B y)

/-- The child lift and mother restriction evaluate the same physical
ancestor at each endpoint, with no factor involving the two widths. -/
theorem joint_wall_ancestor_lift (B : C(ℝ,ℝ)) (lc dc lm dm : ℝ)
    (hc : 0<dc) (hm : 0<dm) (hn : Ioc lc (lc+dc)⊆Ioc lm (lm+dm)) (p : CellL2) :
    let A := wallCoordinateTransfer lc dc lm dm
    A (ancestorExp (ancestorPhysical B lc dc) p)=ancestorExp (ancestorPhysical B lm dm) (A p) := by
  intro A
  apply ext_inner_left ℝ
  intro z
  rw [←ContinuousLinearMap.adjoint_inner_left,←joint_wall_ancestor_symmetric,
    ←ancestor_physical_transfer B lc dc lm dm hc hm hn z,
    ContinuousLinearMap.adjoint_inner_left,joint_wall_ancestor_symmetric]

noncomputable def jointWallConjugatedFlow (Ba Bb : C(ℝ,ℝ)) (S : WallOp) : WallOp :=
  (ancestorExp (-Bb)).comp (S.comp (ancestorExp Ba))

/-- All intermediate reference multipliers cancel exactly on the canonical
path. Only the initial and final ancestor weights remain. -/
theorem joint_wall_conjugated_nodes {n : ℕ} (S : Fin n → WallOp)
    (B : Fin (n+1) → C(ℝ,ℝ)) (i : Fin (n+1)) (p : CellL2) :
    wallForwardNodes (fun j => jointWallConjugatedFlow (B j.castSucc) (B j.succ) (S j)) i p=
      jointWallConjugatedFlow (B 0) (B i) (wallForwardNodes S i) p := by
  induction i using Fin.induction with
  | zero =>
    have inv := ancestor_exp_inverse (-(B 0)) p
    simpa [wallForwardNodes,jointWallConjugatedFlow] using inv.symm
  | succ i H =>
    change ancestorExp (-(B i.succ)) (S i (ancestorExp (B i.castSucc)
      (wallForwardNodes _ i.castSucc p)))=_
    rw [H]
    change ancestorExp (-(B i.succ)) (S i (ancestorExp (B i.castSucc)
      (ancestorExp (-(B i.castSucc)) _)))=_
    rw [ancestor_exp_inverse]
    rfl

theorem joint_wall_conjugated_pair (A B : C(ℝ,ℝ)) (S : WallOp) (x y : CellL2) :
    inner ℝ (jointWallConjugatedFlow A B S x) y=
      inner ℝ (S (ancestorExp A x)) (ancestorExp (-B) y) :=
  joint_wall_ancestor_symmetric _ _ _
end KS.Stability