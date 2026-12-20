import Mathlib.Analysis.SpecificLimits.Normed
open Filter Real
namespace KS.Stability
/-- Uniform certified remainder of any spatial derivative at degree m,
with one factor L from each differentiation of a stable exponential. -/
theorem shock_series_derivative_tail {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (m k : ℕ) (hm : 0<m) (L : ℝ) (lp : 0≤L) (u : ℕ→E)
    (bound : ∀ i : ℕ,‖u i‖≤(L*((m:ℝ)+(i:ℝ)))^k*(1/5:ℝ)^(m+i-1))
    (small : (1+(1/(m:ℝ)))^k/5<1) :
    Summable u ∧ ‖∑' i,u i‖≤(L*(m:ℝ))^k*(1/5:ℝ)^(m-1)/(1-(1+1/(m:ℝ))^k/5) := by
  let c := (1+1/(m:ℝ))^k/5
  let b := (L*(m:ℝ))^k*(1/5:ℝ)^(m-1)
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  have cp : 0≤c := by dsimp [c];positivity
  have bp : 0≤b := by dsimp [b];positivity
  have term (i : ℕ) : (L*((m:ℝ)+(i:ℝ)))^k*(1/5:ℝ)^(m+i-1)≤b*c^i := by
    induction i with
    | zero => simp [b]
    | succ i ih =>
      have fact : (m:ℝ)+((i+1:ℕ):ℝ)≤((m:ℝ)+(i:ℝ))*(1+1/(m:ℝ)) := by
        push_cast
        rw [mul_add,mul_one,mul_one_div]
        linarith only [(le_div_iff₀ mp).mpr (show 1*(m:ℝ)≤(m:ℝ)+(i:ℝ) by simp)]
      have f := pow_le_pow_left₀ (mul_nonneg lp (by positivity)) (mul_le_mul_of_nonneg_left fact lp) k
      rw [←mul_assoc,mul_pow (L*((m:ℝ)+(i:ℝ))) (1+1/(m:ℝ))] at f
      have eq : m+(i+1)-1=(m+i-1)+1 := by omega
      rw [eq,pow_succ,pow_succ c]
      calc _ ≤ ((L*((m:ℝ)+(i:ℝ)))^k*(1+1/(m:ℝ))^k)*((1/5:ℝ)^(m+i-1)*(1/5)) :=
              mul_le_mul_of_nonneg_right f (by positivity)
           _ = ((L*((m:ℝ)+(i:ℝ)))^k*(1/5:ℝ)^(m+i-1))*c := by dsimp only [c];ring
           _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right ih cp
  have major (i : ℕ) := (bound i).trans (term i)
  have sum := (hasSum_geometric_of_lt_one cp small).mul_left b
  have summ := Summable.of_norm_bounded sum.summable major
  have norms : Summable (fun i => ‖u i‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) major sum.summable
  refine ⟨summ,(norm_tsum_le_tsum_norm norms).trans ?_⟩
  have cmp := norms.tsum_le_tsum major sum.summable
  exact cmp.trans_eq (sum.tsum_eq.trans (by dsimp only [c,b];rw [div_eq_mul_inv _ (1-_)]))

end KS.Stability