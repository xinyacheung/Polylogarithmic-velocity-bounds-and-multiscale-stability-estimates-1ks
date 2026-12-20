import KS.Stability.ShockProfiles.SeriesTrueAllDegrees
open Finset
namespace KS.Stability
noncomputable def shotGain (n : ℕ) : ℝ := if n<6 then 1 else if n<9 then 1/32 else 1/1000
theorem shot_gain_pair {i j : ℕ} (h : 14 ≤ i + j) :
    shotGain i*shotGain j≤1/1000 := by
  by_cases a : i<6 <;> by_cases b : i<9 <;> by_cases c : j<6 <;> by_cases d : j<9 <;>
    norm_num [shotGain,a,b,c,d] <;> omega
theorem shot_improved_mass (A : ℕ→ℝ) (nn : ∀ n,0≤A n)
    (base : ∀ n,n<15 → A n≤shotGain n*(1/5:ℝ)^n)
    (step : ∀ n : ℕ,15≤n → 5*(n:ℝ)*A n≤∑ i∈range n,A i*A (n-1-i)) :
    ∀ n,A n≤shotGain n*(1/5:ℝ)^n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<15
    · exact base n small
    · have h15 : 15≤n := by omega
      have pos : 0<5*(n:ℝ) := by
        have : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
        positivity
      have each (i : ℕ) (hi : i∈range n) : A i*A (n-1-i)≤(1/1000)*(1/5:ℝ)^(n-1) := by
        have lt:=mem_range.mp hi
        have total : i+(n-1-i)=n-1 := by omega
        have B := mul_le_mul (ih i lt) (ih (n-1-i) (by omega)) (nn _) ((nn _).trans (ih i lt))
        apply B.trans
        rw [show shotGain i*(1/5:ℝ)^i*(shotGain (n-1-i)*(1/5:ℝ)^(n-1-i))=
          (shotGain i*shotGain (n-1-i))*(1/5:ℝ)^(i+(n-1-i)) by rw [pow_add];ring,total]
        exact mul_le_mul_of_nonneg_right (shot_gain_pair (by omega)) (by positivity)
      apply (mul_le_mul_iff_right₀ pos).mp
      apply (step n h15).trans ((sum_le_sum each).trans_eq ?_)
      rw [shotGain,ite_eq_right (by omega),ite_eq_right (by omega),sum_const,card_range,nsmul_eq_mul]
      have id : (1/5:ℝ)^n=(1/5:ℝ)^(n-1)*(1/5) := by rw [←pow_succ];congr 1;omega
      rw [id];ring

end KS.Stability
