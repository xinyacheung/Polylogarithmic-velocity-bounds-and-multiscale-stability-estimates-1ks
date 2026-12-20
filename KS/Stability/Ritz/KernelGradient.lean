import KS.Stability.Ritz.TailDerivatives
open Set MeasureTheory Filter
open scoped Topology
namespace KS.Stability
noncomputable def shockRitzKernel (T0 T1 : ℝ→ℝ) (s t : ℝ) : ℝ:=
  if s≤t then T0 t+(t-s)*T1 t else T0 s+(s-t)*T1 s
noncomputable def shockRitzKernelGradient (T1 D TV : ℝ→ℝ) (s t : ℝ) : ℝ:=
  if s≤t then -T1 t else -(T1 s+D s+(s-t)*TV s)
/-- Away from its diagonal the true curvature kernel has the two classical
derivative sections used by the continuous projector estimate. -/
theorem shock_ritz_kernel_gradient (T0 T1 D TV : ℝ→ℝ) {s t : ℝ} (ne : s≠t)
    (d0 : HasDerivAt T0 (-(2*T1 s+D s)) s) (d1 : HasDerivAt T1 (-TV s) s) :
    HasDerivAt (fun x=>shockRitzKernel T0 T1 x t)
      (shockRitzKernelGradient T1 D TV s t) s:=by
  rcases lt_or_gt_of_ne ne with st|ts
  · have eq : (fun x=>shockRitzKernel T0 T1 x t)=ᶠ[𝓝 s] (fun x=>T0 t+(t-x)*T1 t):=by
      filter_upwards [Iio_mem_nhds st] with x hx;exact ite_eq_left (le_of_lt hx)
    have h:=(((hasDerivAt_id s).const_sub t).mul_const (T1 t)).const_add (T0 t)
    rw [shockRitzKernelGradient,ite_eq_left st.le]
    apply HasDerivAt.congr_of_eventuallyEq _ eq
    simpa only [neg_one_mul,id_eq] using h
  · have eq : (fun x=>shockRitzKernel T0 T1 x t)=ᶠ[𝓝 s] (fun x=>T0 x+(x-t)*T1 x):=by
      filter_upwards [Ioi_mem_nhds ts] with x hx;exact ite_eq_right (not_le.mpr hx)
    have h:=d0.add (((hasDerivAt_id s).sub_const t).mul d1)
    rw [shockRitzKernelGradient,ite_eq_right (not_le.mpr ts)]
    apply HasDerivAt.congr_of_eventuallyEq _ eq
    change HasDerivAt (fun x=>T0 x+(x-t)*T1 x) (-(2*T1 s+D s)+(1*T1 s+(s-t)* -TV s)) s at h
    convert h using 1; ring
end KS.Stability
