import KS.Stability.JointWalls.WeightedMotherSlots
import KS.Stability.JointWalls.WeightedEndpoints
import KS.Stability.Estimates.PiecewisePhysicalFarCells
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
private theorem wall_ancestor_support (A : C(ℝ,ℝ)) (F : ℝ) (p : CellL2)
    (h : ∀ᵐ y ∂cellMeasure,p y≠0 → A y≤F) :
    ‖ancestorExp A p‖≤Real.exp F*‖p‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [cell_mulC_ae (ancestorExpC A) p,h] with y H hy
  change (ancestorExp A p) y=Real.exp (A y)*p y at H
  rw [H,norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  by_cases z : p y=0
  · simp [z]
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hy z)) (norm_nonneg _)

/-- Reverse weighted propagation gives physical endpoint separation for
the forward conjugated operator. The terminal test sees the inverse
ancestor and both physical weights cancel at their own endpoint. -/
theorem joint_wall_weighted_far_pair (Ba Bb La Lb : C(ℝ,ℝ)) (S : WallOp) (cost F G : ℝ)
    (flow : ∀ q : CellL2,‖ancestorExp (Ba-La) (S.adjoint q)‖≤
      Real.exp cost*‖ancestorExp (Bb-Lb) q‖)
    (p g : CellL2) (hp : ∀ᵐ y ∂cellMeasure,p y≠0 → La y≤F)
    (hg : ∀ᵐ y ∂cellMeasure,g y≠0 → G≤Lb y) :
    |inner ℝ (jointWallConjugatedFlow Ba Bb S p) g|≤Real.exp (cost+F-G)*‖p‖*‖g‖ := by
  let q := ancestorExp (-Bb) g
  have E := flow q
  have terminal : ancestorExp (Bb-Lb) q=ancestorExp (-Lb) g := by
    dsimp only [q]
    rw [joint_wall_ancestor_exp_add,show -Bb+(Bb-Lb)=-Lb by abel]
  rw [terminal] at E
  have pair : inner ℝ (jointWallConjugatedFlow Ba Bb S p) g=
      inner ℝ (ancestorExp La p) (ancestorExp (Ba-La) (S.adjoint q)) := by
    rw [joint_wall_conjugated_pair,←ContinuousLinearMap.adjoint_inner_right,
      joint_wall_ancestor_symmetric La,joint_wall_ancestor_exp_add,
      show Ba-La+La=Ba by abel,←joint_wall_ancestor_symmetric]
  have hi := wall_ancestor_support La F p hp
  have ht := wall_ancestor_support (-Lb) (-G) g (hg.mono (fun _ H ny => neg_le_neg (H ny)))
  rw [pair]
  apply (abs_real_inner_le_norm _ _).trans
  apply (mul_le_mul hi (E.trans (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le))
    (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).trans_eq
  rw [sub_eq_add_neg,Real.exp_add,Real.exp_add];ring
end KS.Stability