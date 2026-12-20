import KS.Stability.Ritz.CellIntegralTools
open Set MeasureTheory Filter
namespace KS.Stability
/-- The measured Schur interaction of P+g on the finite support is
exactly its two diagonal blocks plus twice the single cross block used
by the derivative estimate. -/
theorem shock_ritz_finite_block_split (μ:Measure ℝ) [SFinite μ] (K:ℝ×ℝ→ℝ) (b P g:ℝ→ℝ) (c:ℝ)
    (sym:∀ s t,K (s,t)=K (t,s))
    (ib:Integrable (fun x=>b x*P x) μ) (ig:Integrable (fun x=>b x*g x) μ)
    (pp:Integrable (fun z:ℝ×ℝ=>K z*P z.1*P z.2) (μ.prod μ))
    (gg:Integrable (fun z:ℝ×ℝ=>K z*g z.1*g z.2) (μ.prod μ))
    (gp:Integrable (fun z:ℝ×ℝ=>K z*g z.1*P z.2) (μ.prod μ)):
    let H:=fun f:ℝ→ℝ=>(∫ z:ℝ×ℝ,K z*f z.1*f z.2 ∂μ.prod μ)-(∫ x,b x*f x ∂μ)^2/c
    H (fun x=>P x+g x)=H P+H g+2*((∫ t,P t*(∫ s,K (s,t)*g s ∂μ) ∂μ)-(∫ s,b s*g s ∂μ)*(∫ s,b s*P s ∂μ)/c):=by
  intro H
  let A:=fun z:ℝ×ℝ=>K z*g z.1*P z.2
  let B:=fun z:ℝ×ℝ=>K z*P z.1*g z.2
  have swap : (fun z:ℝ×ℝ=>A z.swap)=B:=by
    funext z;change K (z.2,z.1)*g z.2*P z.1=K z*P z.1*g z.2;rw [sym z.2 z.1];ring
  have bp : Integrable B (μ.prod μ):=swap ▸ gp.swap
  have score : (∫ z,B z ∂μ.prod μ)=∫ z,A z ∂μ.prod μ:=by rw [←swap,integral_prod_swap]
  have evalA : (∫ z,A z ∂μ.prod μ)=∫ t,P t*(∫ s,K (s,t)*g s ∂μ) ∂μ:=by
    rw [integral_prod_symm A gp];apply integral_congr_ae;filter_upwards with t
    change (∫ s,(K (s,t)*g s)*P t ∂μ)=_;rw [integral_mul_const,mul_comm]
  have raw (z:ℝ×ℝ) : K z*(P z.1+g z.1)*(P z.2+g z.2)=
      (K z*P z.1*P z.2+K z*g z.1*g z.2)+(A z+B z):=by dsimp only [A,B];ring
  have split :
      (∫ z,(K z*P z.1*P z.2+K z*g z.1*g z.2)+(A z+B z) ∂μ.prod μ) =
      (∫ z,K z*P z.1*P z.2+K z*g z.1*g z.2 ∂μ.prod μ) + (∫ z,A z+B z ∂μ.prod μ) :=
    integral_add (pp.add gg) (gp.add bp)
  have both : (∫ z,A z+B z ∂μ.prod μ)=(∫ z,A z ∂μ.prod μ)+(∫ z,B z ∂μ.prod μ) :=
    integral_add gp bp
  dsimp only [H];simp_rw [raw,mul_add (b _)];rw [integral_add ib ig,
    split,integral_add pp gg,both,score,evalA];ring
end KS.Stability