import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
open MeasureTheory Set
namespace KS.Stability
/-- Moving a weighted Volterra square onto its genuine curvature variable,
before any projection and without a condition on an endpoint trace. -/
theorem shock_ritz_kernel_fubini (μ : Measure ℝ) [SFinite μ] (A : ℝ→ℝ)
    (K : ℝ→ℝ→ℝ) (g : ℝ→ℝ)
    (full : Integrable (fun z : ℝ×(ℝ×ℝ) =>
      A z.1*(K z.1 z.2.1*g z.2.1)*(K z.1 z.2.2*g z.2.2)) (μ.prod (μ.prod μ))) :
    (∫ x,A x*(∫ s,K x s*g s ∂μ)^2 ∂μ)=
      ∫ p : ℝ×ℝ,(∫ x,A x*K x p.1*K x p.2 ∂μ)*g p.1*g p.2 ∂μ.prod μ := by
  let F:=fun (x : ℝ) (p : ℝ×ℝ) => A x*(K x p.1*g p.1)*(K x p.2*g p.2)
  calc
    _ = ∫ x, ∫ p,F x p ∂μ.prod μ ∂μ := by
      apply integral_congr_ae;filter_upwards with x
      have shape : F x=fun p=>A x*((K x p.1*g p.1)*(K x p.2*g p.2)):=by funext p;dsimp only [F];ring
      rw [shape,integral_const_mul,integral_prod_mul (fun s=>K x s*g s) (fun s=>K x s*g s),sq]
    _ = ∫ p, ∫ x,F x p ∂μ ∂μ.prod μ := integral_integral_swap full
    _ = _ := by
      apply integral_congr_ae;filter_upwards with p
      simp only [F,←integral_mul_const];apply integral_congr_ae;filter_upwards with x;ring
/-- Affine-curvature coupling for the same half-line test and measure. -/
theorem shock_ritz_rank_fubini (μ : Measure ℝ) [SFinite μ] (A : ℝ→ℝ)
    (K : ℝ→ℝ→ℝ) (g : ℝ→ℝ)
    (full : Integrable (fun z : ℝ×ℝ=>A z.1*(K z.1 z.2*g z.2)) (μ.prod μ)) :
    (∫ x,A x*(∫ s,K x s*g s ∂μ) ∂μ)=∫ s,(∫ x,A x*K x s ∂μ)*g s ∂μ := by
  calc
    _ = ∫ x,∫ s,A x*(K x s*g s) ∂μ ∂μ :=by simp only [integral_const_mul]
    _ = ∫ s,∫ x,A x*(K x s*g s) ∂μ ∂μ :=integral_integral_swap full
    _ = _ :=by simp only [←mul_assoc,integral_mul_const]
end KS.Stability