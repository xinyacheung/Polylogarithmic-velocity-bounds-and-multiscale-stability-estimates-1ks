import KS.Stability.Ritz.SchurForm
import KS.Stability.Ritz.KernelAbsolute
open MeasureTheory Set
namespace KS.Stability
/-- A single one-dimensional moment of the coefficient pays all exchanges
of integrals and all pieces of the true curvature expansion. -/
theorem shock_ritz_schur_from_moment (μ : Measure ℝ) [SFinite μ] (A e M : ℝ→ℝ)
    (K : ℝ→ℝ→ℝ) (g : ℝ→ℝ) (a : ℝ) (am : Measurable A) (em : Measurable e)
    (fm : Measurable (fun z : ℝ×ℝ=>K z.1 z.2*g z.2))
    (fi : ∀ᵐ x ∂μ,Integrable (fun s=>K x s*g s) μ)
    (moment : Integrable (fun x=>|A x| *(1+(e x)^2+M x)) μ)
    (cap : ∀ᵐ x ∂μ,(∫ s,|K x s*g s| ∂μ)^2≤M x) :
    let H:=fun x=>∫ s,K x s*g s ∂μ
    (∫ x,A x*(a*e x+H x)^2 ∂μ)=
      a^2*(∫ x,A x*(e x)^2 ∂μ)+2*a*(∫ s,(∫ x,A x*e x*K x s ∂μ)*g s ∂μ)+
      ∫ p : ℝ×ℝ,(∫ x,A x*K x p.1*K x p.2 ∂μ)*g p.1*g p.2 ∂μ.prod μ := by
  intro H
  let L:=fun x=>∫ s,|K x s*g s| ∂μ
  have lm : Measurable L:=(continuous_abs.measurable.comp fm).stronglyMeasurable.integral_prod_right'.measurable
  have hm : Measurable H:=fm.stronglyMeasurable.integral_prod_right'.measurable
  let Q:=fun x=>|A x| *(1+(e x)^2+M x)
  have bound : ∀ᵐ x ∂μ,|H x|≤L x ∧ 0≤L x ∧ 0≤M x ∧
      |e x| *L x≤1+(e x)^2+M x ∧ (e x)^2≤1+(e x)^2+M x ∧
      (L x)^2≤1+(e x)^2+M x:=by
    filter_upwards [cap] with x c
    change (L x)^2≤M x at c
    have hh : |H x|≤L x:=by simpa only [H,L,Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ:=μ) (fun s=>K x s*g s))
    exact ⟨hh,integral_nonneg (fun _=>abs_nonneg _),(sq_nonneg _).trans c,
      by nlinarith only [c,sq_nonneg (|e x|-L x),sq_abs (e x),sq_nonneg (L x),sq_nonneg (e x)],
      by linarith only [c,sq_nonneg (L x)],by linarith only [c,sq_nonneg (e x)]⟩
  have rankI : Integrable (fun x=>|A x*e x| *L x) μ:=by
    apply moment.mono' ((continuous_abs.measurable.comp (am.mul em)).mul lm).aestronglyMeasurable
    filter_upwards [bound] with x h
    change ‖|A x*e x| *L x‖≤_ 
    rw [Real.norm_eq_abs,abs_mul,abs_abs,abs_of_nonneg h.2.1,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left h.2.2.2.1 (abs_nonneg _)
  have kernI : Integrable (fun x=>|A x| *(L x)^2) μ:=by
    apply moment.mono' ((continuous_abs.measurable.comp am).mul (lm.pow_const 2)).aestronglyMeasurable
    filter_upwards [bound] with x h
    change ‖|A x| *(L x)^2‖≤_
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left h.2.2.2.2.2 (abs_nonneg _)
  apply shock_ritz_schur_component μ A e K g a
  · apply moment.mono' (am.mul (em.pow_const 2)).aestronglyMeasurable
    filter_upwards [bound] with x h
    change ‖A x*(e x)^2‖≤_
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (e x))]
    exact mul_le_mul_of_nonneg_left h.2.2.2.2.1 (abs_nonneg _)
  · apply rankI.mono' ((am.mul em).mul hm).aestronglyMeasurable
    filter_upwards [bound] with x h
    change ‖A x*e x*H x‖≤_
    rw [Real.norm_eq_abs,abs_mul];exact mul_le_mul_of_nonneg_left h.1 (abs_nonneg _)
  · apply kernI.mono' (am.mul (hm.pow_const 2)).aestronglyMeasurable
    filter_upwards [bound] with x h
    change ‖A x*(H x)^2‖≤_
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (H x))]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h.1 2
  · exact shock_ritz_rank_absolute μ (fun x=>A x*e x) (fun x s=>K x s*g s) (am.mul em) fm fi rankI
  · exact shock_ritz_kernel_absolute μ A (fun x s=>K x s*g s) am fm fi kernI
end KS.Stability