import KS.Stability.Ritz.TriangleKernel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open Set MeasureTheory
namespace KS.Stability
/-- The diagonal jump in the first kernel derivative contributes D in one
triangle. These two true sections give the four terms of the script's Bd2. -/
theorem shock_ritz_kernel_sections (s A B C : ℝ) :
    (∫ _t in (0:ℝ)..s,A^2)+(∫ t in (0:ℝ)..s,(B+(s-t)*C)^2)=
      s*A^2+s*B^2+s^2*B*C+(s^3/3)*C^2 := by
  let k:=B+s*C
  have eq : (fun t:ℝ=>(B+(s-t)*C)^2)=fun t=> k^2+(-2*k*C)*t+C^2*t^2:=by funext t;dsimp only [k];ring
  have t1 : IntervalIntegrable (fun t:ℝ=>t) volume 0 s:=continuous_id.intervalIntegrable .. 
  have t2 : IntervalIntegrable (fun t:ℝ=>t^2) volume 0 s:=(continuous_id.pow 2).intervalIntegrable ..
  rw [eq,intervalIntegral.integral_add (f:=fun t=>k^2+(-2*k*C)*t) (intervalIntegrable_const.add (t1.const_mul (-2*k*C))) (t2.const_mul (C^2)),
    intervalIntegral.integral_add intervalIntegrable_const (t1.const_mul (-2*k*C)),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  simp only [intervalIntegral.integral_const,smul_eq_mul,sub_zero,integral_id,integral_pow,k]
  ring
end KS.Stability
