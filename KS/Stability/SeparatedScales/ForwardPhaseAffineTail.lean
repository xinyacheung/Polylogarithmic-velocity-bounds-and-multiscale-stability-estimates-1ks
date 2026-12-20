import KS.Stability.SeparatedScales.ForwardPhaseHalfForm
import KS.Stability.Ritz.OmittedMoment
open Set MeasureTheory Filter
namespace KS.Stability.ForwardPhase

theorem affine_tail (A f:ℝ→ℝ) (am:Measurable A) (fm:Measurable f)
    (bound:∀ x>0,|A x|≤0.005*Real.exp (-(7/2)*x))
    (hf:∀ x≥0,AbsolutelyContinuousOnInterval f 0 x) (hd:∀ x≥0,AbsolutelyContinuousOnInterval (deriv f) 0 x)
    (gi:IntegrableOn (fun s=>(deriv (deriv f) s)^2) (Ioi 0)):
    let μ:=ritzHalfMeasure
    let E:=∫ s,(deriv (deriv f) s)^2 ∂μ
    let a:=deriv f 0
    Integrable (fun x=>A x*(f x-f 0)^2) μ ∧ |∫ x,A x*(f x-f 0)^2 ∂μ|≤0.0005*a^2+0.0005*E:=by
  intro μ E a
  let g:=deriv (deriv f)
  let R:=fun x=>∫ s,ritzRamp x s*g s ∂μ
  let b:=fun x=>|A x| *x^2
  let c:=fun x=>|A x| *x^3
  have B:=shock_ritz_omitted_moment A am (by norm_num) (by norm_num) bound 2
  have C:=shock_ritz_omitted_moment A am (by norm_num) (by norm_num) bound 3
  have E0:0≤E:=integral_nonneg (fun _=>sq_nonneg _)
  let F:=fun x=>(2*a^2)*b x+(2*E)*c x
  have I:Integrable F μ:=(B.1.const_mul _).add (C.1.const_mul _)
  have pay:∀ᵐ x ∂μ,|A x*(f x-f 0)^2|≤F x:=by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with x hx
    change 0<x at hx
    have H:= (shock_ritz_primitive_moments g hx.le (hd x hx.le).intervalIntegrable_deriv gi).2
    have P:|R x|≤∫ s,|ritzRamp x s*g s| ∂μ:=by simpa only [R] using abs_integral_le_integral_abs (μ:=μ) (f:=fun s=>ritzRamp x s*g s)
    have Q:(R x)^2≤x^3*E:=(show (R x)^2≤(∫ s,|ritzRamp x s*g s| ∂μ)^2 by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) P 2).trans H
    have rep:f x-f 0=x*a+R x:=by have J:=(shock_ritz_halfline_jets f hx.le (hf x hx.le) (hd x hx.le)).1;linarith
    rw [abs_mul,abs_of_nonneg (sq_nonneg (f x-f 0)),rep]
    calc |A x| *(x*a+R x)^2≤|A x| *(2*a^2*x^2+2*E*x^3):=by
           apply mul_le_mul_of_nonneg_left _ (abs_nonneg _);nlinarith only [Q,sq_nonneg (x*a-R x)]
         _=F x:=by dsimp only [F,b,c];ring
  have J:Integrable (fun x=>A x*(f x-f 0)^2) μ:=by
    apply I.mono' (am.mul ((fm.sub measurable_const).pow_const 2)).aestronglyMeasurable
    exact pay
  refine ⟨J,(abs_integral_le_integral_abs (μ:=μ) (f:=fun x=>A x*(f x-f 0)^2)).trans ((integral_mono_ae J.norm I pay).trans ?_)⟩
  change (∫ x,(2*a^2)*b x+(2*E)*c x ∂μ)≤_
  have Ib:Integrable (fun x=>(2*a^2)*b x) μ:=B.1.const_mul _
  have Ic:Integrable (fun x=>(2*E)*c x) μ:=C.1.const_mul _
  rw [integral_add Ib Ic,integral_const_mul,integral_const_mul]
  have B0:(∫ x,b x ∂μ)≤0.00025:=B.2.trans (by norm_num [Nat.factorial])
  have C0:(∫ x,c x ∂μ)≤0.00025:=C.2.trans (by norm_num [Nat.factorial])
  linarith only [mul_le_mul_of_nonneg_left B0 (by positivity : 0≤2*a^2),mul_le_mul_of_nonneg_left C0 (by positivity : 0≤2*E)]

theorem affine_refund {E a s c Q W:ℝ} (ep:0≤E) (cp:0.65≤c) (sp:s^2≤3*E)
    (Wlow:(1/5)*E+c*(a+s)^2≤W) (tail:W-Q≤0.0005*a^2+0.0005*E):
    0.19*E≤Q:=by
  nlinarith only [ep,sp,Wlow,tail,sq_nonneg (a+2*s),sq_nonneg (a+s),mul_nonneg (sub_nonneg.mpr cp) (sq_nonneg (a+s))]
end KS.Stability.ForwardPhase