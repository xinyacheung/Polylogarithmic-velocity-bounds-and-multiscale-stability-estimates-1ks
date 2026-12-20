import KS.Stability.Reverse.JointStableModeDenominators
open Finset
namespace KS.Stability
/-- Row mass after the two shooting parameters have modulus at most 1/2.
Degree n+1 is stored at index n. -/
noncomputable def shockRowMass (u : (n : ℕ) → Fin (n+2) → ℂ) (n : ℕ) : ℝ :=
  (∑ k,‖u n k‖)*(1/2:ℝ)^(n+1)

/-- The true Cauchy products from two homogeneous rows are assigned to a
single output bin. Summing absolute values charges each product once. -/
theorem shock_series_row_product {γ : Type*} [Fintype γ] [DecidableEq γ] {i j : ℕ} (a : Fin (i+2)→ℂ) (b : Fin (j+2)→ℂ)
    (out : Fin (i+2)→Fin (j+2)→γ) :
    (∑ k : γ,‖∑ s,∑ t,if out s t=k then a s*b t else 0‖)≤
      (∑ s,‖a s‖)*(∑ t,‖b t‖) := by
  calc _ ≤ ∑ k : γ,∑ s,∑ t,if out s t=k then ‖a s‖*‖b t‖ else 0 := by
          apply sum_le_sum;intro k _
          apply (norm_sum_le ..).trans
          apply sum_le_sum;intro s _
          apply (norm_sum_le ..).trans
          apply sum_le_sum;intro t _
          split <;> simp_all
       _ = _ := by
          rw [sum_comm]
          rw [sum_mul]
          apply sum_congr rfl;intro s _
          rw [sum_comm,mul_sum]
          apply sum_congr rfl;intro t _
          simp
/-- The measured first four degree masses and the exact recursive
majorant give the infinite geometric bound. -/
theorem shock_series_all_layers (A : ℕ→ℝ) (nn : ∀ i,0≤A i)
    (small : ∀ i<4,A i≤(1/5:ℝ)^i)
    (step : ∀ n : ℕ,4≤n → (5*(n:ℝ))*A n≤∑ j∈range n,A j*A (n-1-j)) :
    ∀ n : ℕ,A n≤(1/5:ℝ)^n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases low : n<4
    · exact small n low
    have pos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have bound : (∑ j∈range n,A j*A (n-1-j))≤∑ _j∈range n,(1/5:ℝ)^(n-1) := by
      apply sum_le_sum
      intro j hj
      have jn := mem_range.mp hj
      have r := mul_le_mul (ih j jn) (ih (n-1-j) (by omega)) (nn _) (by positivity)
      rwa [←pow_add,show j+(n-1-j)=n-1 by omega] at r
    simp only [sum_const,card_range,nsmul_eq_mul] at bound
    have H := (step n (by omega)).trans bound
    have pow : (1/5:ℝ)^n=(1/5:ℝ)^(n-1)*(1/5) := by
      rw [←pow_succ,show n-1+1=n by omega]
    rw [pow]
    exact (le_of_mul_le_mul_left (a:=5*(n:ℝ)) (by linarith only [H]) (by positivity))


end KS.Stability
