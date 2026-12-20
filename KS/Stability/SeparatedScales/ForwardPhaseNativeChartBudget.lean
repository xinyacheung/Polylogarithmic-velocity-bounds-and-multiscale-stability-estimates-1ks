import KS.Stability.DeepWings.ActualChartActiveParameterBudget
import KS.Stability.Flanks.JumpChartSelection
open Set Filter MeasureTheory
namespace KS.Stability.ForwardPhase

theorem native_chart_budget {φ:H1} {hφ} {j:PhysicalFiniteHeightLayer φ hφ} (w:MacroFlankGateChart j)
    {h T B H mass amp Cl Cq:ℝ} (vp:1≤w.V) (lu:w.l≤w.u) (hp:0<h)
    (wide:40*h*w.V≤w.rad) (rad:w.rad=h*w.V*w.V^(1/12000:ℝ)) (cp:0≤Cq) (mp:0≤mass) (ap:0≤amp)
    (time:0<w.start) (span:j.u+9*h*w.V≤j.v-9*h*w.V)
    (Φ ξ ml mr:ℝ→ℝ) (cf:Continuous Φ) (sel:w.Selected Φ ξ)
    (comp:MacroFlankGateComparison j Φ w.Y ml mr w.s w.l w.u w.V h T w.rad B H):
    let U:=physicalKSHeightSlope φ hφ
    let ψ:=fun t=>macroFlankShapeCutoff w.rad (w.lab t)
    let a:=fun t=>max (w.floor/4) (w.A t)
    let S:=fun t x=>w.mid t+a t*Φ ((a t)^(1/3:ℝ)*(x-ξ t))
    (∀ t∈Icc w.start w.stop,(∫ x in w.pre..w.post,(ψ t x)^2)≤mass*w.rad) →
    (∀ t∈Icc w.start w.stop,∀ x∈Icc w.pre w.post,ψ t x≠0 → |U t x-S t x|≤amp*w.V) →
    (∀ᵐ t ∂volume.restrict (Ioc w.start w.stop),t∈Ioo w.start w.stop →
      |deriv w.mid t|+|deriv w.A t|≤Cl*w.V*(2*w.V^(1-1/24000:ℝ))/w.rad+Cq/w.rad^2*w.spike h ml mr t) →
    ∀ᵐ t ∂volume.restrict (Ioc w.start w.stop),t∈Ioo w.start w.stop → w.floor/2<w.A t →
    let S₁:=fun x=>w.mid t+w.A t*Φ ((w.A t)^(1/3:ℝ)*(x-ξ t))
    (|deriv w.mid t|+102*|deriv w.A t|)*(macroFlankAmplitudeGate w.floor (w.A t)*
      (∫ x in w.pre..w.post,(ψ t x)^2*|U t x-S₁ x|))≤w.price h
      ((2*mass)*B+(102*Cl)^2) ((2*mass)*(2+12*macroFlankKernelCap)+102*Cq*(amp*mass)) ml mr t:=by
  intro U ψ a S wid caps raw
  have good (t:ℝ) (ht:t∈Ioo w.start w.stop) (on:w.floor/2<w.A t):
      w.objective Φ (ξ t) t≤w.objective Φ (w.lab t) t:=by
    rw [←(sel.2.2.2 t ht on).1]
    have low:BddBelow (range (fun q=>w.objective Φ q t)):=⟨0,fun _ ⟨q,hq⟩=>hq ▸
      intervalIntegral.integral_nonneg (w.box lu (zero_le_one.trans vp)) (fun _ _=>by positivity)⟩
    exact csInf_le low ⟨_,rfl⟩
  have H:=actual_deep_wing_chart_active_parameter_budget (B₁:=102) w vp lu hp wide rad cp mp ap time span Φ ξ ml mr cf comp wid caps good raw
  have fp:0<w.floor:=by have pos:=zero_lt_one.trans_le vp;unfold MacroFlankGateChart.floor;positivity
  filter_upwards [H] with t budget ht live
  have active:max (w.floor/4) (w.A t)=w.A t:=max_eq_right (by linarith)
  simpa only [active,show max (1:ℝ) 102=102 by norm_num] using budget ht
end KS.Stability.ForwardPhase
