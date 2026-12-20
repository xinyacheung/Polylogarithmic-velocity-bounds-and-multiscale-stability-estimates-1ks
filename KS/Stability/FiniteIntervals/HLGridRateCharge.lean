import KS.Stability.JointWalls.WeightedEndpoints
import Mathlib.Algebra.BigOperators.Fin
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The clamped product pays exactly the sum of the signed log-prices
of its factors when they are tested on every genuine terminal datum. -/
theorem finite_HL_grid_rate_charge {N : ℕ} (S : Fin N→WallOp) (B : Fin (N+1)→C(ℝ,ℝ))
    (charge : Fin N→ℝ) (U : ℝ) (total : ∑ i,charge i≤U) :
    let J:=fun i : Fin N=>jointWallConjugatedFlow (B i.castSucc) (B i.succ) (S i)
    (∀ i g,‖ContinuousLinearMap.adjoint (J i) g‖≤Real.exp (charge i)*‖g‖) →
    ‖jointWallConjugatedFlow (B 0) (B (Fin.last N)) (wallForwardNodes S (Fin.last N))‖≤Real.exp U := by
  intro J cell
  have one (i : Fin N) : ‖J i‖≤Real.exp (charge i) := by
    have H:=ContinuousLinearMap.opNorm_le_bound (ContinuousLinearMap.adjoint (J i)) (Real.exp_pos _).le (cell i)
    simpa only [LinearIsometryEquiv.norm_map] using H
  have pref (i : Fin (N+1)) (g : CellL2) : ‖wallForwardNodes J i g‖≤Real.exp (Fin.partialSum charge i)*‖g‖ := by
    induction i using Fin.induction with
    | zero => simp [wallForwardNodes]
    | succ i ih =>
      change ‖J i (wallForwardNodes J i.castSucc g)‖≤_
      rw [Fin.partialSum_succ,Real.exp_add]
      calc
        _ ≤ ‖J i‖*‖wallForwardNodes J i.castSucc g‖ := (J i).le_opNorm _
        _ ≤ Real.exp (charge i)*(Real.exp (Fin.partialSum charge i.castSucc)*‖g‖) :=
          mul_le_mul (one i) ih (norm_nonneg _) (Real.exp_pos _).le
        _ = _ := by ring
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
  intro g
  have H:=pref (Fin.last N) g
  have last : Fin.partialSum charge (Fin.last N)=∑ i,charge i := by
    simp only [Fin.partialSum,Fin.val_last]
    rw [List.take_of_length_le (by simp),Fin.sum_ofFn]
  simp only [J,joint_wall_conjugated_nodes,last] at H
  exact H.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr total) (norm_nonneg _))
end KS.Stability