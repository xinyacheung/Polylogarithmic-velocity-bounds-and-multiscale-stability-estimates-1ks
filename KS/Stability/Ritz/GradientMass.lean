import KS.Stability.Ritz.KernelGradient
import KS.Stability.Ritz.KernelSections
import KS.Stability.Ritz.HalflineKernelData
open Set MeasureTheory
namespace KS.Stability
/-- The continuous first-kernel derivative has the script's exact squared
Hilbert--Schmidt norm; the jump across the diagonal contributes D to the
lower triangle and has no separate area mass. -/
theorem shock_ritz_gradient_mass (T1 D TV : ℝ→ℝ) :
    let μ:=ritzHalfMeasure
    let U:=fun z : ℝ×ℝ=>if z.1≤z.2 then (T1 z.2)^2 else 0
    let L:=fun z : ℝ×ℝ=>if z.2<z.1 then (T1 z.1+D z.1+(z.1-z.2)*TV z.1)^2 else 0
    Integrable U (μ.prod μ) → Integrable L (μ.prod μ) →
    (∫ z : ℝ×ℝ,(shockRitzKernelGradient T1 D TV z.1 z.2)^2 ∂μ.prod μ)=
      ∫ s,s*(T1 s)^2+s*(T1 s+D s)^2+s^2*(T1 s+D s)*TV s+(s^3/3)*(TV s)^2 ∂μ := by
  intro μ U L ui li
  have eq : (fun z : ℝ×ℝ=>(shockRitzKernelGradient T1 D TV z.1 z.2)^2)=fun z=>U z+L z:=by
    funext z;by_cases h:z.1≤z.2
    · simp [shockRitzKernelGradient,U,L,h,not_lt.mpr h]
    · simp [shockRitzKernelGradient,U,L,h,lt_of_not_ge h];ring
  rw [eq,integral_add ui li,integral_prod_symm U ui,integral_prod L li,←integral_add ui.integral_prod_right li.integral_prod_left]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with s sp
  have ul : (fun x:ℝ=>U (x,s))=(Iic s).indicator (fun _=>(T1 s)^2):=by
    funext x;by_cases h:x≤s <;> simp [U,h]
  have ll : (fun t:ℝ=>L (s,t))=(Iio s).indicator (fun t=>(T1 s+D s+(s-t)*TV s)^2):=by
    funext t;by_cases h:t<s <;> simp [L,h]
  change (∫ x,U (x,s) ∂μ)+(∫ x,L (s,x) ∂μ)=_
  rw [ul,ll,integral_indicator measurableSet_Iic,integral_indicator measurableSet_Iio]
  dsimp only [μ,ritzHalfMeasure]
  rw [Measure.restrict_restrict measurableSet_Iic,Measure.restrict_restrict measurableSet_Iio,
    inter_comm (Iic s) (Ioi 0),Ioi_inter_Iic,inter_comm (Iio s) (Ioi 0),Ioi_inter_Iio,←integral_Ioc_eq_integral_Ioo,
    ←intervalIntegral.integral_of_le sp.le,←intervalIntegral.integral_of_le sp.le]
  exact shock_ritz_kernel_sections s (T1 s) (T1 s+D s) (TV s)
end KS.Stability