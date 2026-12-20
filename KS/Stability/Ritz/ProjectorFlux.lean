import KS.Stability.Ritz.ProjectorPrimitive
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
open Set MeasureTheory
namespace KS.Stability
/-- Moving a sampled derivative onto the primitive of a real zero-mean L²
complement has no boundary trace at either end of the actual projection interval. -/
theorem shock_ritz_projector_flux (K g : ℝ→ℝ) {a b : ℝ}
    (kg : AbsolutelyContinuousOnInterval K a b) (gi : IntervalIntegrable g volume a b)
    (cancel : (∫ s in a..b,g s)=0) :
    (∫ s in a..b,K s*g s)= -(∫ s in a..b,deriv K s*(∫ u in a..s,g u)):=by
  let G:=fun s=>∫ u in a..s,g u
  have acG : AbsolutelyContinuousOnInterval G a b:=gi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have ibp:=kg.integral_mul_deriv_eq_deriv_mul acG
  have aa : G a=0:=by simp [G]
  have bb : G b=0:=cancel
  rw [aa,bb,mul_zero,mul_zero,sub_zero,zero_sub] at ibp
  apply Eq.trans _ ibp
  apply intervalIntegral.integral_congr_ae
  filter_upwards [gi.ae_hasDerivAt_integral] with s hd hs
  rw [show deriv G s=g s from (hd (uIoc_subset_uIcc hs) _ left_mem_uIcc).deriv]
end KS.Stability