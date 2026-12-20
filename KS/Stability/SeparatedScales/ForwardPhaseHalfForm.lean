import KS.Stability.Ritz.ActualSector
import KS.Stability.Estimates.ShellTimeCauchy
open Set MeasureTheory Filter
namespace KS.Stability.ForwardPhase

noncomputable def forwardScalar (V:ℝ→ℝ):ℝ:=∫ x,V x*x^2 ∂ritzHalfMeasure
noncomputable def forwardRow (V:ℝ→ℝ) (s:ℝ):ℝ:=∫ x,V x*x*ritzRamp x s ∂ritzHalfMeasure
noncomputable def forwardKernel (V:ℝ→ℝ) (s t:ℝ):ℝ:=∫ x,V x*ritzRamp x s*ritzRamp x t ∂ritzHalfMeasure
noncomputable def forwardSchur (V g:ℝ→ℝ):ℝ:=
  (∫ q:ℝ×ℝ,forwardKernel V q.1 q.2*g q.1*g q.2 ∂ritzHalfMeasure.prod ritzHalfMeasure)-
    (∫ s,forwardRow V s*g s ∂ritzHalfMeasure)^2/forwardScalar V

theorem origin_half_form (V f:ℝ→ℝ) (vm:Measurable V) (iv:IntegrableOn (fun x=>|V x| *(1+x)^3) (Ioi 0))
    (hf:∀ x≥0,AbsolutelyContinuousOnInterval f 0 x) (hd:∀ x≥0,AbsolutelyContinuousOnInterval (deriv f) 0 x)
    (gi:IntegrableOn (fun s=>(deriv (deriv f) s)^2) (Ioi 0)) (cp:0<forwardScalar V) :
    let μ:=ritzHalfMeasure
    let g:=deriv (deriv f)
    (∫ x,V x*(f x-f 0)^2 ∂μ)=forwardSchur V g+
      forwardScalar V*(deriv f 0+(∫ x,forwardRow V x*g x ∂μ)/forwardScalar V)^2:=by
  intro μ g
  let E:=∫ s,(g s)^2 ∂μ
  have E0:0≤E:=integral_nonneg (fun _=>sq_nonneg _)
  have locg (x:ℝ) (xp:0≤x):IntervalIntegrable g volume 0 x:=(hd x xp).intervalIntegrable_deriv
  obtain ⟨⟨rm,ri⟩,_⟩:=shock_ritz_halfline_kernel_data g (measurable_deriv _) locg
  have good:∀ᵐ x ∂μ,0<x:=ae_restrict_mem measurableSet_Ioi
  have moment:Integrable (fun x=>|V x| *(1+x^2+x^3*E)) μ:=by
    apply (iv.const_mul (3+E)).mono' ((continuous_abs.measurable.comp vm).mul ((measurable_const.add (measurable_id.pow_const 2)).add ((measurable_id.pow_const 3).mul measurable_const))).aestronglyMeasurable
    filter_upwards [good] with x hx
    change 0<x at hx
    change ‖|V x| *(1+x^2+x^3*E)‖≤(3+E)*(|V x| *(1+x)^3)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤|V x| *(1+x^2+x^3*E))]
    calc |V x| *(1+x^2+x^3*E) ≤ |V x| *((3+E)*(1+x)^3):=by
           apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
           nlinarith only [E0,hx.le,sq_nonneg x,pow_nonneg hx.le 3,mul_nonneg E0 hx.le,mul_nonneg E0 (sq_nonneg x)]
         _=_:=by ring
  have form:=shock_ritz_schur_from_moment μ V id (fun x=>x^3*E) ritzRamp g (deriv f 0) vm measurable_id rm ri moment
    (good.mono (fun x hx=>(shock_ritz_primitive_moments g hx.le (locg x hx.le) gi).2))
  have J:(∫ x,V x*(f x-f 0)^2 ∂μ)=∫ x,V x*(deriv f 0*x+∫ s,ritzRamp x s*g s ∂μ)^2 ∂μ:=by
    apply integral_congr_ae;filter_upwards [good] with x hx
    have H:=(shock_ritz_halfline_jets f hx.le (hf x hx.le) (hd x hx.le)).1
    have h:f x-f 0=deriv f 0*x+∫ s,ritzRamp x s*g s ∂μ:=by linarith only [H]
    rw [h]
  dsimp only [id_eq] at form
  rw [J,form]
  let b:=∫ s,forwardRow V s*g s ∂μ
  let k:=∫ q:ℝ×ℝ,forwardKernel V q.1 q.2*g q.1*g q.2 ∂μ.prod μ
  change (deriv f 0)^2*forwardScalar V+2*deriv f 0*b+k=(k-b^2/forwardScalar V)+forwardScalar V*(deriv f 0+b/forwardScalar V)^2
  exact (shock_ritz_schur_square (a:=deriv f 0) (b:=b) (B:=k) cp).trans (add_comm _ _)

end KS.Stability.ForwardPhase