import KS.Stability.Ritz.GridEncoding
open Complex Finset
namespace KS.Stability
/-- Each rounded step is priced against the same complex rate. The true
step has norm at most one, so only additive defects accumulate. -/
theorem ritz_oscillator {a r s : ℂ} {A : ℕ→ℂ} (n : ℕ) {e d η B : ℝ} (rate : ‖r‖≤1)
    (start : ‖A 0-a‖≤e) (dr : ‖s-r‖≤d)
    (cap : ∀ i<n,‖A i‖≤B) (round : ∀ i<n,‖A (i+1)-A i*s‖≤η) :
    ‖A n-a*r^n‖≤e+n*(η+B*d) := by
  induction n with
  | zero => simpa using start
  | succ n ih =>
    have step:=round n (by omega)
    have prev:=ih (fun i hi=>cap i (by omega)) (fun i hi=>round i (by omega))
    rw [show A (n+1)-a*r^(n+1)=(A (n+1)-A n*s)+A n*(s-r)+(A n-a*r^n)*r by rw [pow_succ];ring]
    apply (norm_add_le ..).trans
    apply (add_le_add (norm_add_le ..) (le_refl _)).trans
    simp only [norm_mul]
    have h1:=mul_le_mul (cap n (by omega)) dr (norm_nonneg _) ((norm_nonneg _).trans (cap n (by omega)))
    have h2:=(mul_le_mul_of_nonneg_left rate (norm_nonneg (A n-a*r^n))).trans_eq (mul_one _)
    push_cast;linarith
theorem ritz_oscillator_sum {ι : Type*} (I : Finset ι) (truth nominal : ι→ℂ) (fees : ι→ℝ)
    (pay : ∀ i∈I,‖nominal i-truth i‖≤fees i) :
    ‖(∑ i∈I,nominal i)-∑ i∈I,truth i‖≤∑ i∈I,fees i := by
  rw [←sum_sub_distrib];exact (norm_sum_le ..).trans (sum_le_sum pay)

end KS.Stability
