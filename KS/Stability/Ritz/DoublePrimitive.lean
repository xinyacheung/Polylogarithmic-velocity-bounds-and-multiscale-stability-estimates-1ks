import KS.Stability.Ritz.HalflineJets
import KS.Stability.Ritz.ProjectorFlux
open Set MeasureTheory Filter
namespace KS.Stability
/-- The nonaffine half-line Volterra displacement is the true primitive
of the first primitive, even when the latter has no zero trace at x. -/
theorem shock_ritz_double_primitive (g : ℝ→ℝ) {x : ℝ} (xp : 0≤x)
    (gi : IntervalIntegrable g volume 0 x) :
    let G:=fun u=>∫ s in (0:ℝ)..u,g s
    (∫ s,ritzStep x s*g s ∂ritzHalfMeasure)=G x ∧
      (∫ s,ritzRamp x s*g s ∂ritzHalfMeasure)=∫ u in (0:ℝ)..x,G u := by
  intro G
  let X:=fun s:ℝ=>x-s
  have P (f : ℝ→ℝ) : (∫ s,(Ioc 0 x).indicator f s ∂ritzHalfMeasure)=∫ s in (0:ℝ)..x,f s:=by
    rw [ritzHalfMeasure,integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (show Ioc (0:ℝ) x⊆Ioi 0 from fun _ h=>h.1),intervalIntegral.integral_of_le xp]
  have step : (fun s=>ritzStep x s*g s)=(Ioc 0 x).indicator g:=by
    funext s;by_cases m:s∈Ioc 0 x <;> simp [ritzStep,m]
  have ramp : (fun s=>ritzRamp x s*g s)=(Ioc 0 x).indicator (fun s=>X s*g s):=by
    funext s;by_cases m:s∈Ioc 0 x <;> simp [ritzRamp,X,m]
  rw [step,ramp,P,P]
  refine ⟨rfl,?_⟩
  have acG : AbsolutelyContinuousOnInterval G 0 x:=gi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have acX : AbsolutelyContinuousOnInterval X 0 x:=(show ContDiff ℝ 1 X from contDiff_const.sub contDiff_id).contDiffOn.absolutelyContinuousOnInterval
  have trueG : (∫ s in (0:ℝ)..x,X s*g s)=∫ s in (0:ℝ)..x,X s*deriv G s:=by
    apply intervalIntegral.integral_congr_ae;filter_upwards [gi.ae_hasDerivAt_integral] with s D h
    rw [show deriv G s=g s from (D (uIoc_subset_uIcc h) _ left_mem_uIcc).deriv]
  rw [trueG,acX.integral_mul_deriv_eq_deriv_mul acG]
  have dX (s:ℝ) : deriv X s= -1:=by dsimp only [X];simp
  simp only [X,sub_self,zero_mul,sub_zero,G,intervalIntegral.integral_same,mul_zero,dX,neg_one_mul,intervalIntegral.integral_neg,zero_sub,neg_neg]
end KS.Stability