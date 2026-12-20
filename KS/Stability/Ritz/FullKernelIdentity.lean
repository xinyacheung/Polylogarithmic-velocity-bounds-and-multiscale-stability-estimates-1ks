import KS.Stability.Ritz.KernelGradient
import KS.Stability.Ritz.FreeTraceCoefficients
open Set MeasureTheory
namespace KS.Stability
/-- The full symmetric curvature kernel obtained from the two actual
Volterra terms is exactly the same T0/T1 kernel on both open triangles
and on the positive diagonal. -/
theorem shock_ritz_full_kernel_identity (V D : ℝ→ℝ) (vm : Measurable V)
    (iv : IntegrableOn (fun x=>|V x| *(1+x)^3) (Ioi 0)) {s t : ℝ} (sp : 0<s) (tp : 0<t) :
    let T0:=fun v=>(∫ x in Ici v,V x*(x-v)^2)+∫ x in Ici v,D x
    let T1:=fun v=>∫ x in Ici v,V x*(x-v)
    let pair:=fun (A : ℝ→ℝ) (K : ℝ→ℝ→ℝ) a b=>∫ x,A x*K x a*K x b ∂ritzHalfMeasure
    pair V ritzRamp s t+pair D ritzStep s t=shockRitzKernel T0 T1 s t := by
  intro T0 T1 pair
  have int (v : ℝ) (vp : 0<v) (j : ℕ) (j3 : j≤3) :
      IntegrableOn (fun x=>V x*(x-v)^j) (Ici v):=by
    apply (iv.mono_set (show Ici v⊆Ioi 0 from fun _ h=>vp.trans_le h)).mono' (vm.mul ((measurable_id.sub measurable_const).pow_const j)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ici (a:=v))] with x hx
    change ‖V x*(x-v)^j‖≤|V x| *(1+x)^3
    have xpos:=vp.trans_le hx
    have diff : 0≤x-v:=sub_nonneg.mpr hx
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg diff]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (pow_le_pow_left₀ diff (by linarith : x-v≤1+x) j).trans (pow_le_pow_right₀ (by linarith : 1≤1+x) j3)
  have tr (a b : ℝ) (hp : 0<a) (hab : a≤b) :
      pair V ritzRamp a b+pair D ritzStep a b=T0 b+(b-a)*T1 b:=by
    apply shock_ritz_triangle_kernel V D hp hab (int b (hp.trans_le hab) 2 (by decide))
    simpa only [pow_one] using int b (hp.trans_le hab) 1 (by decide)
  have sym (A : ℝ→ℝ) (K : ℝ→ℝ→ℝ) :
      pair A K s t=pair A K t s:=by
    apply integral_congr_ae;filter_upwards with x;ring
  by_cases st : s≤t
  · rw [shockRitzKernel,ite_eq_left st];exact tr _ _ sp st
  · rw [shockRitzKernel,ite_eq_right st,sym V ritzRamp,sym D ritzStep];exact tr _ _ tp (le_of_not_ge st)
end KS.Stability
