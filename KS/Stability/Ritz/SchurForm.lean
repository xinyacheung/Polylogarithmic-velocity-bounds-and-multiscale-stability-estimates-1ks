import KS.Stability.Ritz.KernelFubini
open MeasureTheory
namespace KS.Stability
/-- Each of the two lower-order coefficients contributes an actual affine
square, its rank vector, and its continuous curvature kernel. -/
theorem shock_ritz_schur_component (μ : Measure ℝ) [SFinite μ] (A e : ℝ→ℝ)
    (K : ℝ→ℝ→ℝ) (g : ℝ→ℝ) (a : ℝ) :
    let H:=fun x=>∫ s,K x s*g s ∂μ
    Integrable (fun x=>A x*(e x)^2) μ →
    Integrable (fun x=>A x*e x*H x) μ → Integrable (fun x=>A x*(H x)^2) μ →
    Integrable (fun z : ℝ×ℝ=>A z.1*e z.1*(K z.1 z.2*g z.2)) (μ.prod μ) →
    Integrable (fun z : ℝ×(ℝ×ℝ) =>
      A z.1*(K z.1 z.2.1*g z.2.1)*(K z.1 z.2.2*g z.2.2)) (μ.prod (μ.prod μ)) →
    (∫ x,A x*(a*e x+H x)^2 ∂μ)=
      a^2*(∫ x,A x*(e x)^2 ∂μ)+2*a*(∫ s,(∫ x,A x*e x*K x s ∂μ)*g s ∂μ)+
      ∫ p : ℝ×ℝ,(∫ x,A x*K x p.1*K x p.2 ∂μ)*g p.1*g p.2 ∂μ.prod μ := by
  intro H w l q r b
  have coeff : (fun x=>A x*(a*e x+H x)^2)=fun x=>a^2*(A x*(e x)^2)+2*a*(A x*e x*H x)+A x*(H x)^2:=by funext x;ring
  rw [coeff,integral_add (f:=fun x=>a^2*(A x*(e x)^2)+2*a*(A x*e x*H x)) ((w.const_mul (a^2)).add (l.const_mul (2*a))) q,integral_add (w.const_mul (a^2)) (l.const_mul (2*a)),integral_const_mul,integral_const_mul]
  dsimp only [H]
  rw [shock_ritz_rank_fubini μ (fun x=>A x*e x) K g r,shock_ritz_kernel_fubini μ A K g b]
/-- Exact elimination of the single free affine trace. -/
theorem shock_ritz_schur_square {a b c B : ℝ} (cp : 0<c) :
    a^2*c+2*a*b+B=c*(a+b/c)^2+(B-b^2/c):=by field_simp;ring
end KS.Stability