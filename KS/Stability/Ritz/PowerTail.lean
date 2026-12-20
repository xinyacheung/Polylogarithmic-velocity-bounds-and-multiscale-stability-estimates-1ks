import KS.Stability.Ritz.PowerMajorant
namespace KS.Stability
theorem ritz_power_tail {a : ℕ→ℝ} {M x decay : ℝ} (nn : ∀ k,0≤a k)
    (sa : Summable a) (total : ∑' k,a k≤M) (hx : 0≤x) (hl : 0≤decay)
    (j : ℕ) (hj : j≤4) :
    let c:=(33:ℝ)^j/4^33*Real.exp (-33*decay*x)
    let t:=fun k : ℕ=>a (k+33)*(((k+33:ℕ):ℝ)^j/4^(k+33))*Real.exp (-((k+33:ℕ):ℝ)*decay*x)
    Summable t ∧ ∑' k,t k≤M*c := by
  intro c t
  have hc : 0≤c := by dsimp [c];positivity
  have S : Summable (fun k=>a (k+33)) := (summable_nat_add_iff 33).mpr sa
  have L (k : ℕ) : (((k+33:ℕ):ℝ)^j/4^(k+33))≤(33:ℝ)^j/4^33 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      apply le_trans _ ih
      simpa only [Nat.succ_add,Nat.cast_succ] using shock_ritz_tail_ratio hj (show 33≤k+33 by omega)
  have bound (k : ℕ) : t k≤a (k+33)*c := by
    have le : -((k+33:ℕ):ℝ)*decay*x≤ -33*decay*x := by push_cast;nlinarith [mul_nonneg (show 0≤(k:ℝ) by positivity) (mul_nonneg hl hx)]
    dsimp [t,c];rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (L k) (Real.exp_le_exp.mpr le) (Real.exp_pos _).le (by positivity)) (nn _)
  have nt (k : ℕ) : 0≤t k := by dsimp [t];exact mul_nonneg (mul_nonneg (nn _) (by positivity)) (Real.exp_pos _).le
  have B:=S.mul_right c
  have T:=Summable.of_nonneg_of_le nt bound B
  refine ⟨T,(T.tsum_le_tsum bound B).trans ?_⟩
  rw [tsum_mul_right]
  apply mul_le_mul_of_nonneg_right _ hc
  have eq:=sa.sum_add_tsum_nat_add 33
  have h:=Finset.sum_nonneg (s:=Finset.range 33) (fun k _=>nn k)
  linarith

end KS.Stability
