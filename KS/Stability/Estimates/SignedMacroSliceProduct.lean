import KS.Stability.JointWalls.PhysicalChildSlices
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Uniformly contractive complete pieces have no accumulated prefactor.
The only remaining cost is the single true terminal fragment. -/
theorem signed_macro_slice_product {n z : ℕ} (S : Fin n→WallOp) (B : Fin (n+1)→C(ℝ,ℝ))
    (cut : Fin (z+1)→Fin (n+1)) (start : cut 0=0) (order : Monotone cut) (E : ℝ)
    (whole : ∀ i : Fin z,‖jointWallConjugatedFlow (B (cut i.castSucc)) (B (cut i.succ))
      (jointWallSlice S (cut i.castSucc) (cut i.succ))‖≤1)
    (tail : ‖jointWallConjugatedFlow (B (cut (Fin.last z))) (B (Fin.last n))
      (jointWallSlice S (cut (Fin.last z)) (Fin.last n))‖≤Real.exp E) :
    ‖jointWallConjugatedFlow (B 0) (B (Fin.last n)) (wallForwardNodes S (Fin.last n))‖≤Real.exp E := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
  intro x
  let y:=fun i=>wallForwardNodes S i (ancestorExp (B 0) x)
  let Y:=fun i=>ancestorExp (-(B i)) (y i)
  have link (p q : Fin (n+1)) (pq : p≤q) :
      jointWallConjugatedFlow (B p) (B q) (jointWallSlice S p q) (Y p)=Y q := by
    change ancestorExp (-(B q)) (jointWallSlice S p q (ancestorExp (B p) (ancestorExp (-(B p)) (y p))))=_
    rw [ancestor_exp_inverse]
    exact congrArg (ancestorExp (-(B q))) (joint_wall_slice_prefix S p q pq _)
  have block (i : Fin (z+1)) : ‖Y (cut i)‖≤‖x‖ := by
    induction i using Fin.induction with
    | zero =>
      rw [start]
      change ‖ancestorExp (-(B 0)) (ancestorExp (B 0) x)‖≤_
      rw [←neg_neg (B 0),neg_neg,ancestor_exp_inverse]
    | succ i ih =>
      rw [←link _ _ (order (Fin.castSucc_le_succ i))]
      exact ((jointWallConjugatedFlow _ _ _).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_right (whole i) (norm_nonneg _)).trans (by simpa only [one_mul] using ih))
  change ‖Y (Fin.last n)‖≤_
  rw [←link _ _ (Fin.le_last (cut (Fin.last z)))]
  exact ((jointWallConjugatedFlow _ _ _).le_opNorm _).trans
    (mul_le_mul tail (block _) (norm_nonneg _) (Real.exp_pos _).le)
end KS.Stability
