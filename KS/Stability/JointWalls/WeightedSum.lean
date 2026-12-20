import KS.Stability.JointWalls.Partition
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
private theorem delta_sum (n : ℕ) (E : Fin (n+1) → ℝ) :
    ∑ i : Fin n,(E i.succ-E i.castSucc)=E (Fin.last n)-E 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have H := ih (fun i => E i.castSucc)
    change (∑ i : Fin n,(E i.succ.castSucc-E i.castSucc.castSucc))+
      (E (Fin.last (n+1))-E (Fin.last n).castSucc)=_
    change (∑ i : Fin n,(E i.succ.castSucc-E i.castSucc.castSucc))=_ at H
    rw [H,Fin.castSucc_zero]; ring

/-- Weighting by remaining time to the last node charges all forward
dissipation from the original datum, with one exponential over total time. -/
theorem joint_wall_forward_sum {n : ℕ} (t E : Fin (n+1) → ℝ) (cost : Fin n → ℝ)
    (rate : ℝ) (hr : 0≤rate) (ord : Monotone t) (hn : ∀ i,0≤cost i)
    (h : ∀ i,E i.succ+cost i≤E i.castSucc*Real.exp (rate*(t i.succ-t i.castSucc))) :
    E (Fin.last n)+(∑ i,cost i)≤E 0*Real.exp (rate*(t (Fin.last n)-t 0)) := by
  let w := fun i => Real.exp (rate*(t (Fin.last n)-t i))
  have leaf (i : Fin n) : cost i≤ -(E i.succ*w i.succ-E i.castSucc*w i.castSucc) := by
    have H := mul_le_mul_of_nonneg_right (h i) (Real.exp_pos (rate*(t (Fin.last n)-t i.succ))).le
    have K := mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_nonneg hr
      (sub_nonneg.mpr (ord (Fin.le_last i.succ))))) (hn i)
    have join : Real.exp (rate*(t i.succ-t i.castSucc))*w i.succ=w i.castSucc := by
      unfold w; rw [←Real.exp_add]; congr 1; ring
    change (E i.succ+cost i)*w i.succ≤(E i.castSucc*Real.exp _)*w i.succ at H
    rw [mul_assoc,join] at H
    change cost i*1≤cost i*w i.succ at K
    linarith only [H,K]
  have S := Finset.sum_le_sum (s := Finset.univ) (fun i _ => leaf i)
  rw [Finset.sum_neg_distrib,delta_sum n (fun i => E i*w i)] at S
  simp only [w,sub_self,mul_zero,Real.exp_zero,mul_one] at S
  linarith only [S]

/-- Reflection of the integrating factor pays the reverse sweep from its
terminal datum, preserving every physical chronological interval. -/
theorem joint_wall_reverse_sum {n : ℕ} (t E : Fin (n+1) → ℝ) (cost : Fin n → ℝ)
    (rate : ℝ) (hr : 0≤rate) (ord : Monotone t) (hn : ∀ i,0≤cost i)
    (h : ∀ i,E i.castSucc+cost i≤E i.succ*Real.exp (rate*(t i.succ-t i.castSucc))) :
    E 0+(∑ i,cost i)≤E (Fin.last n)*Real.exp (rate*(t (Fin.last n)-t 0)) := by
  let w := fun i => Real.exp (rate*(t i-t 0))
  have leaf (i : Fin n) : cost i≤E i.succ*w i.succ-E i.castSucc*w i.castSucc := by
    have H := mul_le_mul_of_nonneg_right (h i) (Real.exp_pos (rate*(t i.castSucc-t 0))).le
    have K := mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_nonneg hr
      (sub_nonneg.mpr (ord (Fin.zero_le i.castSucc))))) (hn i)
    have join : Real.exp (rate*(t i.succ-t i.castSucc))*w i.castSucc=w i.succ := by
      unfold w; rw [←Real.exp_add]; congr 1; ring
    change (E i.castSucc+cost i)*w i.castSucc≤(E i.succ*Real.exp _)*w i.castSucc at H
    rw [mul_assoc,join] at H
    change cost i*1≤cost i*w i.castSucc at K
    linarith only [H,K]
  have S := Finset.sum_le_sum (s := Finset.univ) (fun i _ => leaf i)
  rw [delta_sum n (fun i => E i*w i)] at S
  simp only [w,sub_self,mul_zero,Real.exp_zero,mul_one] at S
  linarith only [S]
end KS.Stability