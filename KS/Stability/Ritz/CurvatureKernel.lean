import KS.Stability.Ritz.FullKernelIdentity
import KS.Stability.Ritz.KernelAbsolute
import KS.Stability.Ritz.SharpPrimitive
open Set MeasureTheory Filter
namespace KS.Stability
/-- The nonaffine coefficient form of any genuine L² curvature is its
script kernel on the full product. This applies to cut and complementary
curvatures without reconstructing a parity test for either of them. -/
theorem shock_ritz_curvature_kernel (V D g:ℝ→ℝ) (vm:Measurable V) (dm:Measurable D)
    (gm:Measurable g) (gi:MemLp g 2 ritzHalfMeasure)
    (loc:∀ x≥0,IntervalIntegrable g volume 0 x)
    (w:IntegrableOn (fun x=>|V x| *(1+x)^3) (Ioi 0))
    (iv:IntegrableOn (fun x=>|V x| *x^3) (Ioi 0)) (id:IntegrableOn (fun x=>|D x| *x) (Ioi 0)):
    let μ:=ritzHalfMeasure
    let T0:=fun v=>(∫ x in Ici v,V x*(x-v)^2)+∫ x in Ici v,D x
    let T1:=fun v=>∫ x in Ici v,V x*(x-v)
    let R:=fun x=>∫ s,ritzRamp x s*g s ∂μ
    let S:=fun x=>∫ s,ritzStep x s*g s ∂μ
    (∫ x,V x*(R x)^2 ∂μ)+(∫ x,D x*(S x)^2 ∂μ)=∫ z:ℝ×ℝ,shockRitzKernel T0 T1 z.1 z.2*g z.1*g z.2 ∂μ.prod μ:=by
  intro μ T0 T1 R S
  let E:=∫ s,(g s)^2 ∂μ
  have good : ∀ᵐ x ∂μ,0<x:=ae_restrict_mem measurableSet_Ioi
  obtain ⟨⟨mr,ir⟩,⟨ms,is⟩⟩:=shock_ritz_halfline_kernel_data g gm loc
  have bounds (x:ℝ) (hx:0<x):=shock_ritz_primitive_moments g hx.le (loc x hx.le) gi.integrable_sq
  have slot (A W:ℝ→ℝ) (K:ℝ→ℝ→ℝ) (am:Measurable A) (km:Measurable (fun z:ℝ×ℝ=>K z.1 z.2*g z.2))
      (ki:∀ᵐ x ∂μ,Integrable (fun s=>K x s*g s) μ) (vi:Integrable (fun x=>|A x| *W x) μ)
      (cap:∀ x>0,(∫ s,|K x s*g s| ∂μ)^2≤W x*E) :
      let H:=fun z:ℝ×ℝ=>(∫ x,A x*K x z.1*K x z.2 ∂μ)*g z.1*g z.2
      Integrable H (μ.prod μ) ∧ (∫ x,A x*(∫ s,K x s*g s ∂μ)^2 ∂μ)=∫ z,H z ∂μ.prod μ:=by
    intro H
    have lm:Measurable (fun x=>∫ s,|K x s*g s| ∂μ):=(continuous_abs.measurable.comp km).stronglyMeasurable.integral_prod_right'.measurable
    have pay : Integrable (fun x=>|A x| *(∫ s,|K x s*g s| ∂μ)^2) μ:=by
      apply (vi.mul_const E).mono' ((continuous_abs.measurable.comp am).mul (lm.pow_const 2)).aestronglyMeasurable
      filter_upwards [good] with x hx;change ‖|A x| *(∫ s,|K x s*g s| ∂μ)^2‖≤_
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)),mul_assoc]
      exact mul_le_mul_of_nonneg_left (cap x hx) (abs_nonneg _)
    have triple:=shock_ritz_kernel_absolute μ A (fun x s=>K x s*g s) am km ki pay
    refine ⟨triple.integral_prod_right.congr ?_,shock_ritz_kernel_fubini μ A K g triple⟩
    filter_upwards with z
    simp only [H,←integral_mul_const];apply integral_congr_ae;filter_upwards with x;ring
  obtain ⟨ri,rval⟩:=slot V (fun x=>x^3) ritzRamp vm mr ir iv (fun x hx=>(bounds x hx).2)
  obtain ⟨si,sval⟩:=slot D (fun x=>x) ritzStep dm ms is id (fun x hx=>(bounds x hx).1)
  rw [rval,sval,←integral_add ri si]
  have pos : ∀ᵐ z:ℝ×ℝ ∂μ.prod μ,0<z.1 ∧ 0<z.2:=by
    apply (Measure.ae_prod_iff_ae_ae ((measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_const measurable_snd))).mpr
    filter_upwards [good] with s hs;filter_upwards [good] with t ht;exact ⟨hs,ht⟩
  apply integral_congr_ae;filter_upwards [pos] with z hz
  change (∫ x,V x*ritzRamp x z.1*ritzRamp x z.2 ∂μ)*g z.1*g z.2+(∫ x,D x*ritzStep x z.1*ritzStep x z.2 ∂μ)*g z.1*g z.2=_
  rw [←add_mul,←add_mul,shock_ritz_full_kernel_identity V D vm w hz.1 hz.2]
end KS.Stability