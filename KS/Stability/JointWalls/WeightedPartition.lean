import KS.Stability.JointWalls.WeightedReceiver
import KS.Stability.JointWalls.WeightedObservationIntegral
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Cauchy on the jointly indexed actual increments, after summing the
weighted child and mother reserves along their one shared partition. -/
theorem joint_wall_weighted_partition {n : ℕ} (t E F G : Fin (n+1) → ℝ)
    (X Y : Fin n → ℝ) (rate C δ P : ℝ) (x y : CellL2)
    (ord : Monotone t) (hC : 0≤C) (hr : 0≤rate) (hP : 192≤P)
    (xf : ∀ i,0≤X i) (yf : ∀ i,0≤Y i) (fend : 0≤F (Fin.last n)) (ginit : 0≤G 0)
    (fstart : F 0≤‖x‖^2) (gterm : G (Fin.last n)≤2*‖y‖^2)
    (forward : ∀ i,F i.succ+X i/P≤F i.castSucc*Real.exp (rate*(t i.succ-t i.castSucc)))
    (reverse : ∀ i,G i.castSucc+Y i/96≤G i.succ*Real.exp (rate*(t i.succ-t i.castSucc)))
    (shell : ∀ i,|E i.succ-E i.castSucc|≤C*Real.exp (-δ)*(Real.sqrt (X i)*Real.sqrt (Y i))) :
    |E (Fin.last n)-E 0|≤P*C*Real.exp (rate*(t (Fin.last n)-t 0)-δ)*‖x‖*‖y‖ := by
  let R := rate*(t (Fin.last n)-t 0)
  have PP : 0<P := by linarith only [hP]
  have Fsum := joint_wall_forward_sum t F (fun i => X i/P) rate hr ord (fun i => div_nonneg (xf i) PP.le) forward
  have Gsum := joint_wall_weighted_mother_sum t G Y rate hr ord yf ginit reverse y gterm
  rw [←Finset.sum_div] at Fsum
  have up : (∑ i,X i)/P≤‖x‖^2*Real.exp R :=
    (le_add_of_nonneg_left fend).trans (Fsum.trans (mul_le_mul_of_nonneg_right fstart (Real.exp_pos _).le))
  have XB := (div_le_iff₀ PP).mp up
  have YB := Gsum.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP (sq_nonneg ‖y‖)) (Real.exp_pos R).le)
  have roots := mul_le_mul (Real.sqrt_le_sqrt XB) (Real.sqrt_le_sqrt YB) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [←Real.sqrt_mul (by positivity : 0≤‖x‖^2*Real.exp R*P),
    show ‖x‖^2*Real.exp R*P*(P*‖y‖^2*Real.exp R)=(P*‖x‖*‖y‖*Real.exp R)^2 by ring,
    Real.sqrt_sq (by positivity)] at roots
  have tel (m : ℕ) (H : Fin (m+1) → ℝ) : ∑ i : Fin m,(H i.succ-H i.castSucc)=H (Fin.last m)-H 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      have K := ih (fun i => H i.castSucc)
      change (∑ i : Fin m,(H i.succ.castSucc-H i.castSucc.castSucc))+(H (Fin.last (m+1))-H (Fin.last m).castSucc)=_
      rw [K,Fin.castSucc_zero];ring
  rw [←tel n E]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply (Finset.sum_le_sum (fun i _ => shell i)).trans
  rw [←Finset.mul_sum]
  have H := (Real.sum_sqrt_mul_sqrt_le Finset.univ xf yf).trans roots
  apply (mul_le_mul_of_nonneg_left H (mul_nonneg hC (Real.exp_pos _).le)).trans_eq
  change _=P*C*Real.exp (R-δ)*‖x‖*‖y‖
  rw [sub_eq_add_neg,Real.exp_add];ring
end KS.Stability