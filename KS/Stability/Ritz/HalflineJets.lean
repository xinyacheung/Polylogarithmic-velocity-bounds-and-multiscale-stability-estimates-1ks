import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import KS.Stability.Reverse.JointActualFlatSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
open Set MeasureTheory
namespace KS.Stability
noncomputable def ritzHalfMeasure : Measure ℝ:=volume.restrict (Ioi 0)
noncomputable def ritzRamp (x s : ℝ) : ℝ:=(Ioc 0 x).indicator (fun u=>x-u) s
noncomputable def ritzStep (x s : ℝ) : ℝ:=(Ioc 0 x).indicator (fun _=>1) s
private theorem ramp_set (x : ℝ) : Ioc 0 x∩Ioi (0:ℝ)=Ioc 0 x:=inter_eq_left.mpr (fun _ h=>h.1)
/-- Exact physical representative of a half-line H² jet. Both affine
traces are visible before imposing even or odd symmetry. -/
theorem shock_ritz_halfline_jets (f : ℝ→ℝ) {x : ℝ} (xp : 0≤x)
    (hf : AbsolutelyContinuousOnInterval f 0 x)
    (hd : AbsolutelyContinuousOnInterval (deriv f) 0 x) :
    let g:=deriv (deriv f)
    f x=f 0+x*deriv f 0+∫ s,ritzRamp x s*g s ∂ritzHalfMeasure ∧
    deriv f x=deriv f 0+∫ s,ritzStep x s*g s ∂ritzHalfMeasure := by
  intro g
  have P (h : ℝ→ℝ) :
      (∫ s,(Ioc 0 x).indicator h s ∂ritzHalfMeasure)=∫ s in (0:ℝ)..x,h s:=by
    rw [ritzHalfMeasure,integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,ramp_set,intervalIntegral.integral_of_le xp]
  have ramp : (∫ s,ritzRamp x s*g s ∂ritzHalfMeasure)=∫ s in (0:ℝ)..x,(x-s)*g s:=by
    simpa only [ritzRamp,Set.indicator_mul_left] using P (fun s=>(x-s)*g s)
  have step : (∫ s,ritzStep x s*g s ∂ritzHalfMeasure)=∫ s in (0:ℝ)..x,g s:=by
    have eq : (fun s=>ritzStep x s*g s)=(Ioc 0 x).indicator g:=by
      funext s;by_cases m : s∈Ioc 0 x <;> simp [ritzStep,m]
    rw [eq,P]
  rw [ramp,step]
  let X:=fun s : ℝ=>x-s
  have smooth : ContDiff ℝ 1 X:=contDiff_const.sub contDiff_id
  have formula:=smooth.contDiffOn.absolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hd
  have dx (s : ℝ) : deriv X s= -1:=by dsimp only [X];simp
  simp only [dx,neg_one_mul,intervalIntegral.integral_neg,hf.integral_deriv_eq_sub] at formula
  have flux:=hd.integral_deriv_eq_sub
  dsimp only [X,sub_self,zero_mul,sub_zero] at formula
  change _ ∧ deriv f x=deriv f 0+∫ s in (0:ℝ)..x,deriv (deriv f) s
  constructor
  · dsimp only [g];linarith only [formula]
  · linarith only [flux]
end KS.Stability