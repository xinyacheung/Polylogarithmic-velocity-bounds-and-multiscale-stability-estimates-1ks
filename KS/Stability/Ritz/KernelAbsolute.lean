import KS.Stability.Ritz.KernelFubini
open MeasureTheory Set
namespace KS.Stability
/-- Reduce the signed kernel Fubini hypotheses to one-dimensional
absolute moments of its actual curvature primitive. -/
theorem shock_ritz_kernel_absolute (μ : Measure ℝ) [SFinite μ]
    (A : ℝ→ℝ) (F : ℝ→ℝ→ℝ) (a : Measurable A) (f : Measurable (Function.uncurry F))
    (fi : ∀ᵐ x ∂μ,Integrable (F x) μ)
    (moment : Integrable (fun x=>|A x| *(∫ s,|F x s| ∂μ)^2) μ) :
    Integrable (fun p : ℝ×(ℝ×ℝ)=>A p.1*F p.1 p.2.1*F p.1 p.2.2) (μ.prod (μ.prod μ)) := by
  let G:=fun p : ℝ×(ℝ×ℝ)=>A p.1*F p.1 p.2.1*F p.1 p.2.2
  have one : Measurable (fun p : ℝ×(ℝ×ℝ)=>F p.1 p.2.1):=f.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have two : Measurable (fun p : ℝ×(ℝ×ℝ)=>F p.1 p.2.2):=f.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  apply (integrable_prod_iff (f:=G) (((a.comp measurable_fst).mul one).mul two).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [fi] with x hx
    simpa only [G,mul_assoc] using (hx.mul_prod hx).const_mul (A x)
  · apply moment.congr
    filter_upwards with x
    have split : (fun y : ℝ×ℝ=>‖G (x,y)‖)=fun y=>|A x| *(|F x y.1| *|F x y.2|):=by
      funext y;simp only [G,Real.norm_eq_abs,abs_mul,mul_assoc]
    change |A x| *(∫ s,|F x s| ∂μ)^2=∫ y,‖G (x,y)‖ ∂μ.prod μ
    rw [split,integral_const_mul,integral_prod_mul (fun s=>|F x s|) (fun s=>|F x s|),sq]
theorem shock_ritz_rank_absolute (μ : Measure ℝ) [SFinite μ] (A : ℝ→ℝ)
    (F : ℝ→ℝ→ℝ) (a : Measurable A) (f : Measurable (Function.uncurry F))
    (fi : ∀ᵐ x ∂μ,Integrable (F x) μ)
    (moment : Integrable (fun x=>|A x| *(∫ s,|F x s| ∂μ)) μ) :
    Integrable (fun p : ℝ×ℝ=>A p.1*F p.1 p.2) (μ.prod μ):=by
  apply (integrable_prod_iff (f:=fun p:ℝ×ℝ=>A p.1*F p.1 p.2) ((a.comp measurable_fst).mul f).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [fi] with x hx;exact hx.const_mul (A x)
  · apply moment.congr
    filter_upwards with x;simp only [Real.norm_eq_abs,abs_mul,integral_const_mul]
end KS.Stability