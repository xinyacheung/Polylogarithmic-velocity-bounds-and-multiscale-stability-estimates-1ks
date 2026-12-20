import KS.Stability.JointWalls.WeightedEndpoints
import KS.Stability.JointWalls.TransferReceiver
import KS.Stability.JointWalls.WeightedSum
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- The receiving weight cancels the inverse ancestor on the actual
terminal datum before the two Davies norms are charged. -/
theorem joint_wall_weighted_receiver (B : C(ℝ,ℝ)) (lc dc lm dm : ℝ → ℝ) (b o h u κ : ℝ) (hk : 0≤κ)
    (cd : 0<dc b) (md : 0<dm b) (nest : Ioc (lc b) (lc b+dc b)⊆Ioc (lm b) (lm b+dm b))
    (I : Set ℝ) (y : CellL2) (supp : ∀ᵐ z ∂cellMeasure,z∉I → y z=0)
    (near : ∀ z∈I,lc b+dc b*z∈Icc (o-h+u*b) (o+h+u*b)) :
    let Ac := ancestorPhysical B (lc b) (dc b)
    let Am := ancestorPhysical B (lm b) (dm b)
    let Q := wallCoordinateTransfer (lc b) (dc b) (lm b) (dm b)
    motherEndpointEnergy lm (fun t => lm t+dm t) (o+h) (o-h) u κ b
      (ancestorExp Am (Q (ancestorExp (-Ac) y)))≤2*‖y‖^2 := by
  intro Ac Am Q
  have H := joint_wall_ancestor_lift B (lc b) (dc b) (lm b) (dm b) cd md nest (ancestorExp (-Ac) y)
  change Q (ancestorExp Ac (ancestorExp (-Ac) y))=ancestorExp Am (Q (ancestorExp (-Ac) y)) at H
  rw [←H,ancestor_exp_inverse]
  exact joint_wall_transfer_receiver lc dc lm dm b o h u κ hk cd md nest I y supp near

/-- Aggregate the actual two-sign reserves before applying Cauchy. A
single terminal receiver pays the whole common partition. -/
theorem joint_wall_weighted_mother_sum {n : ℕ} (t E : Fin (n+1) → ℝ) (J : Fin n → ℝ)
    (rate : ℝ) (hr : 0≤rate) (ord : Monotone t) (hn : ∀ i,0≤J i) (h0 : 0≤E 0)
    (leaf : ∀ i,E i.castSucc+J i/96≤E i.succ*Real.exp (rate*(t i.succ-t i.castSucc)))
    (y : CellL2) (recv : E (Fin.last n)≤2*‖y‖^2) :
    (∑ i,J i)≤192*‖y‖^2*Real.exp (rate*(t (Fin.last n)-t 0)) := by
  have H := joint_wall_reverse_sum t E (fun i => J i/96) rate hr ord (fun i => div_nonneg (hn i) (by norm_num)) leaf
  rw [←Finset.sum_div] at H
  have R := mul_le_mul_of_nonneg_right recv (Real.exp_pos (rate*(t (Fin.last n)-t 0))).le
  linarith only [H,R,h0]
end KS.Stability