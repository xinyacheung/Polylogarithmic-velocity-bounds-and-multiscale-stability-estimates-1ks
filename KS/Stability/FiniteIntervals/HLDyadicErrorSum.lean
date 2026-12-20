import KS.Stability.FiniteIntervals.HLPhysicalDyadicSupport

open Set
namespace KS.Stability
/-- Each fixed-scale cost contributes once per doubling, while a geometric
scale error incurs a uniformly bounded price. -/
theorem finite_HL_dyadic_error_sum (A ε θ : ℝ) (n : ℕ) (E : ℕ → ℝ)
    (hA : 0≤A) (hθ₀ : 0≤θ) (hθ : θ<1)
    (hE : ∀ i<n,E i≤A*θ^i+ε) :
    (∑ i∈Finset.range n,E i)≤A/(1-θ)+n*ε := by
  have g : (∑ i∈Finset.range n,θ^i)≤1/(1-θ) := by
    have id (m : ℕ) : (∑ i∈Finset.range m,θ^i)*(1-θ)=1-θ^m := by
      induction m with
      | zero => simp
      | succ j ih =>
        rw [Finset.sum_range_succ,add_mul,ih,pow_succ]; ring
    apply (le_div_iff₀ (sub_pos.mpr hθ)).mpr
    rw [id]
    linarith only [pow_nonneg hθ₀ n]
  calc
    _ ≤ ∑ i∈Finset.range n,(A*θ^i+ε) := Finset.sum_le_sum (fun i hi => hE i (Finset.mem_range.mp hi))
    _ = A*(∑ i∈Finset.range n,θ^i)+n*ε := by simp [Finset.sum_add_distrib,Finset.mul_sum]
    _ ≤ _ := by
      have pre := mul_le_mul_of_nonneg_left g hA
      rw [mul_one_div] at pre
      linarith only [pre]
/-- Choose the outer length on the true dyadic chain. The logarithm controls
only the accumulated scale-independent error. -/
theorem finite_HL_terminal_dyadic (r Q : ℝ) (hr : 0<r) (hq : 2*r≤Q) :
    ∃ n : ℕ, 2*r≤(2:ℝ)^n*r ∧ (2:ℝ)^n*r≤Q ∧ Q<2*((2:ℝ)^n*r) ∧
      (n:ℝ)≤Real.log (Q/r)/Real.log 2 := by
  have div : 1≤Q/r := (le_div_iff₀ hr).mpr (by linarith)
  obtain ⟨n,lo,hi⟩ := exists_nat_pow_near div (show (1:ℝ)<2 by norm_num)
  have hlo := (le_div_iff₀ hr).mp lo
  have hhi := (div_lt_iff₀ hr).mp hi
  rw [pow_succ] at hhi
  have one : 1≤n := by
    by_contra! h
    obtain rfl : n=0 := by omega
    norm_num at hhi
    linarith only [hhi,hq]
  have two : (2:ℝ)≤2^n := by
    simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) one
  refine ⟨n,mul_le_mul_of_nonneg_right two hr.le,hlo,by linarith only [hhi],?_⟩
  apply (le_div_iff₀ (Real.log_pos (by norm_num))).mpr
  simpa only [Real.log_pow] using Real.log_le_log (show (0:ℝ)<2^n by positivity) lo

end KS.Stability
