import KS.Stability.Ritz.ExpEnclosure
import KS.Stability.Ritz.LaplaceMoments
open Complex Finset Set MeasureTheory
namespace KS.Stability
theorem ritz_unit_monomial (j : ℕ) :
    (∫ t : ℝ in 0..1,(t:ℂ)^j)=(1:ℂ)/(j+1) := by
  simp_rw [←Complex.ofReal_pow]
  have E:=RCLike.intervalIntegral_ofReal (𝕜:=ℂ) (a:=(0:ℝ)) (b:=1) (μ:=volume) (f:=fun t=>t^j)
  calc _ = ((∫ t : ℝ in 0..1,t^j : ℝ):ℂ) := E
       _ = _ := by rw [integral_pow];norm_num
theorem ritz_cell_moment {u : ℂ} (_cap : ‖u‖≤13/50) (j N : ℕ) :
    (∫ t : ℝ in 0..1,(t:ℂ)^j*ritzTaylor (u*t) N)=
      ∑ m∈range N,(u^m/(m.factorial:ℂ))/((j+m:ℕ)+1) := by
  have E (t : ℝ) : (t:ℂ)^j*ritzTaylor (u*t) N=∑ m∈range N,(u^m/(m.factorial:ℂ))*(t:ℂ)^(j+m) := by
    unfold ritzTaylor;rw [mul_sum];apply sum_congr rfl;intro m _;rw [mul_pow,pow_add];ring
  simp_rw [E];rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl;intro m _;rw [intervalIntegral.integral_const_mul,ritz_unit_monomial];ring
  · intro m _;apply Continuous.intervalIntegrable;fun_prop
theorem ritz_cell_moment_enclosed {u : ℂ} (cap : ‖u‖≤13/50) (j : ℕ) :
    ‖(∫ t : ℝ in 0..1,(t:ℂ)^j*Complex.exp (u*t))-
      ∑ m∈range 25,(u^m/(m.factorial:ℂ))/((j+m:ℕ)+1)‖≤1/10^24 := by
  rw [←ritz_cell_moment cap,←intervalIntegral.integral_sub]
  · have H:=intervalIntegral.norm_integral_le_of_norm_le_const (C:=(1/10^24:ℝ)) (a:=0) (b:=1)
        (f:=fun t : ℝ=>(t:ℂ)^j*Complex.exp (u*t)-(t:ℂ)^j*ritzTaylor (u*t) 25)
    apply le_trans (H ?_) (by norm_num)
    intro t ht
    have T : t∈Ioc (0:ℝ) 1 := by simpa using ht
    have B : ‖(t:ℂ)‖≤1 := by simp [Real.norm_eq_abs,abs_of_nonneg T.1.le,T.2]
    have R : ‖u*t‖≤13/50 := by rw [norm_mul];exact (mul_le_mul_of_nonneg_left B (norm_nonneg u)).trans (by simpa using cap)
    rw [←mul_sub,norm_mul,norm_pow]
    exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) B) (ritz_exp_25 R) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · apply Continuous.intervalIntegrable;fun_prop
  · apply Continuous.intervalIntegrable;unfold ritzTaylor;fun_prop

end KS.Stability
