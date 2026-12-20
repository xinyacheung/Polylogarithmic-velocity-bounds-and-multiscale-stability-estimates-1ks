import KS.Stability.Ritz.GridEncoding
import Mathlib.Analysis.Complex.Exponential
open Finset Complex
namespace KS.Stability
noncomputable def ritzTaylor (z : ℂ) (N : ℕ) := ∑ m∈range N,z^m/(m.factorial:ℂ)
theorem ritz_exp_25 {z : ℂ} (hz : ‖z‖≤13/50) :
    ‖Complex.exp z-ritzTaylor z 25‖≤1/10^24 := by
  apply (Complex.exp_bound (hz.trans (by norm_num)) (by decide : 0<25)).trans
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz 25) (by positivity)).trans
  norm_num [Nat.factorial]
theorem ritz_cell_exp {b : ℂ} (cap : ‖b‖≤(101/100:ℝ)*32) {x : ℝ} (hx : |x|≤1/128) :
    ‖Complex.exp (-b*x)-ritzTaylor (-b*x) 25‖≤1/10^24 := by
  apply ritz_exp_25
  rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul cap hx (abs_nonneg _) (by norm_num)).trans (by norm_num)
end KS.Stability
