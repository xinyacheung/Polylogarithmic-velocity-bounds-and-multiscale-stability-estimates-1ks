import KS.Stability.Ritz.SharpPrimitive
open Set MeasureTheory Filter
namespace KS.Stability
/-- The measured difference of two coefficient slots is evaluated on one
curvature, so its physical form error has no factor two. -/
theorem shock_ritz_omitted_form (v d g:ℝ→ℝ) (vm:Measurable v) (dm:Measurable d)
    (gm:Measurable g) (gi:MemLp g 2 ritzHalfMeasure)
    (loc:∀ x≥0,IntervalIntegrable g volume 0 x) (iv:IntegrableOn (fun x=>|v x| *x^3) (Ioi 0))
    (id:IntegrableOn (fun x=>|d x| *x) (Ioi 0)) :
    let μ:=ritzHalfMeasure
    let R:=fun x=>∫ s,ritzRamp x s*g s ∂μ
    let S:=fun x=>∫ s,ritzStep x s*g s ∂μ
    let E:=∫ s,(g s)^2 ∂μ
    Integrable (fun x=>v x*(R x)^2) μ ∧ Integrable (fun x=>d x*(S x)^2) μ ∧
    |(∫ x,v x*(R x)^2 ∂μ)+(∫ x,d x*(S x)^2 ∂μ)|≤((∫ x,|v x| *x^3 ∂μ)/3+(∫ x,|d x| *x ∂μ))*E:=by
  intro μ R S E
  obtain ⟨⟨mr,_⟩,⟨ms,_⟩⟩:=shock_ritz_halfline_kernel_data g gm loc
  have E0 : 0≤E:=integral_nonneg (fun _=>sq_nonneg _)
  have good : ∀ᵐ x ∂μ,0<x:=ae_restrict_mem measurableSet_Ioi
  have slot (A P W:ℝ→ℝ) (a:Measurable A) (p:Measurable P) (i:Integrable (fun x=>|A x| *W x) μ)
      (cap:∀ x>0,(P x)^2≤W x*E) : Integrable (fun x=>A x*(P x)^2) μ ∧
      |∫ x,A x*(P x)^2 ∂μ|≤(∫ x,|A x| *W x ∂μ)*E:=by
    have point : ∀ᵐ x ∂μ,|A x*(P x)^2|≤(|A x| *W x)*E:=good.mono (fun x hx=>by
      rw [abs_mul,abs_of_nonneg (sq_nonneg (P x)),mul_assoc];exact mul_le_mul_of_nonneg_left (cap x hx) (abs_nonneg _))
    have int : Integrable (fun x=>A x*(P x)^2) μ:=(i.mul_const E).mono' (a.mul (p.pow_const 2)).aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using point)
    refine ⟨int,abs_integral_le_integral_abs.trans ((integral_mono_ae int.abs (i.mul_const E) point).trans_eq ?_)⟩
    rw [integral_mul_const]
  have ix : Integrable (fun x=>|v x| *(x^3/3)) μ:=by
    change IntegrableOn (fun x=>|v x| *(x^3/3)) (Ioi 0) volume
    have H : IntegrableOn (fun x=>(|v x| *x^3)/3) (Ioi 0) volume:=iv.div_const 3
    exact H.congr_fun (fun x _=>by ring) measurableSet_Ioi
  have r:=slot v R (fun x=>x^3/3) vm mr.stronglyMeasurable.integral_prod_right'.measurable ix
    (fun x hx=>(shock_ritz_sharp_primitive g gi hx.le).1)
  have s:=slot d S (fun x=>x) dm ms.stronglyMeasurable.integral_prod_right'.measurable id
    (fun x hx=>(shock_ritz_sharp_primitive g gi hx.le).2)
  refine ⟨r.1,s.1,(abs_add_le _ _).trans ((add_le_add r.2 s.2).trans_eq ?_)⟩
  simp_rw [←mul_div_assoc];rw [integral_div];ring
end KS.Stability