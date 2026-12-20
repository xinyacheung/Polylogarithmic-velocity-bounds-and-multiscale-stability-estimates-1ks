import KS.Stability.SeparatedScales.PolylogPathDyadicEndpoints
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Real
namespace KS.Stability
/-- The dyadic path length uses the logarithm of the actual finite
clock; the short-step PDE residual costs M^(15/16), prior to any
large-time bootstrap on the background. -/
theorem polylog_path_clock_price (n : ℕ) (np : 0<n) (M T C D : ℝ)
    (mp : 0<M) (cp : 0≤C) (_dp : 0≤D) (dm : D≤C*M^(7/8:ℝ))
    (clock : (n:ℝ)≤2+M*T) :
    2*((Nat.log 2 n+1:ℕ):ℝ)*Real.sqrt (2*(4*D/(2/M)))≤
      4*(1+Real.log (2+M*T)/Real.log 2)*Real.sqrt C*M^(15/16:ℝ) := by
  have two : 0<Real.log 2 := Real.log_pos (by norm_num)
  have nn : (0:ℝ)<n := by exact_mod_cast np
  have power : (2:ℝ)^(Nat.log 2 n)≤n := by exact_mod_cast Nat.pow_log_le_self 2 np.ne'
  have logb := Real.log_le_log (by positivity : 0<(2:ℝ)^(Nat.log 2 n)) (power.trans clock)
  rw [Real.log_pow] at logb
  have scale : (Nat.log 2 n:ℝ)≤Real.log (2+M*T)/Real.log 2 := (le_div_iff₀ two).2 logb
  have sqM : (M^(15/16:ℝ))^2=M^(7/8:ℝ)*M := by
    rw [←Real.rpow_mul_natCast mp.le,←Real.rpow_add_one mp.ne']
    norm_num
  have sqC := Real.sq_sqrt cp
  have bound : Real.sqrt (2*(4*D/(2/M)))≤2*Real.sqrt C*M^(15/16:ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · rw [show 2*(4*D/(2/M))=4*D*M by field_simp,mul_pow,mul_pow,sqC,sqM]
      nlinarith only [mul_le_mul_of_nonneg_right dm mp.le]
  have pos : 0≤1+Real.log (2+M*T)/Real.log 2 := by
    have H : 0≤(Nat.log 2 n:ℝ) := by positivity
    linarith
  rw [Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ (2*(1+Real.log (2+M*T)/Real.log 2))*(2*Real.sqrt C*M^(15/16:ℝ)) :=
      mul_le_mul (by linarith) bound (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring
end KS.Stability
