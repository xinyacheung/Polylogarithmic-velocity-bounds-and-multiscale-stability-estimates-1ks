import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace KS.Stability

/-- At natural age h=M^(-4/3), the exact linear and nonlinear time
weights in one staggered KS derivative step yield the same exponent.
The input nonlinear budget is only on derivatives through order n. -/
theorem natural_staggered_derivative_step (M C Dlin Dprod Z L N : ℝ)
    (hM : 1 ≤ M) (hC : 0 ≤ C) (n : ℕ)
    (hL : L ≤ Dlin*M^(1+(n : ℝ)/3)) (hN : N ≤ Dprod*M^(2+(n : ℝ)/3))
    (hstep : let h := M^(-(4/3) : ℝ)
      Z ≤ C*h^(-(1/4) : ℝ)*L+2*C*h^(1/2 : ℝ)*N) :
    Z ≤ C*(Dlin+2*Dprod)*M^(1+((n+1 : ℕ) : ℝ)/3) := by
  let h := M^(-(4/3) : ℝ)
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hh : 0 < h := Real.rpow_pos_of_pos hM₀ _
  have e₁ : h^(-(1/4) : ℝ) = M^(1/3 : ℝ) := by
    dsimp only [h]
    rw [← Real.rpow_mul hM₀.le]
    congr 1
    norm_num
  have e₂ : h^(1/2 : ℝ) = M^(-(2/3) : ℝ) := by
    dsimp only [h]
    rw [← Real.rpow_mul hM₀.le]
    congr 1
    norm_num
  have p₁ : M^(1/3 : ℝ)*M^(1+(n : ℝ)/3) = M^(1+((n+1 : ℕ) : ℝ)/3) := by
    rw [← Real.rpow_add hM₀]
    congr 1
    push_cast
    ring
  have p₂ : M^(-(2/3) : ℝ)*M^(2+(n : ℝ)/3) = M^(1+((n+1 : ℕ) : ℝ)/3) := by
    rw [← Real.rpow_add hM₀]
    congr 1
    push_cast
    ring
  apply hstep.trans
  rw [e₁,e₂]
  calc
    _ ≤ C*M^(1/3 : ℝ)*(Dlin*M^(1+(n : ℝ)/3))+
        2*C*M^(-(2/3) : ℝ)*(Dprod*M^(2+(n : ℝ)/3)) :=
      add_le_add (mul_le_mul_of_nonneg_left hL (by positivity))
        (mul_le_mul_of_nonneg_left hN (by positivity))
    _ = C*Dlin*(M^(1/3 : ℝ)*M^(1+(n : ℝ)/3))+
        2*C*Dprod*(M^(-(2/3) : ℝ)*M^(2+(n : ℝ)/3)) := by ring
    _ = _ := by rw [p₁,p₂]; ring


end KS.Stability
