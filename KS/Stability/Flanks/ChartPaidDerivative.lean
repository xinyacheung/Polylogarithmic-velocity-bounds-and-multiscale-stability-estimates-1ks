import KS.Stability.Flanks.ChartDerivative
import KS.Stability.Flanks.JumpChartSelection
open Set MeasureTheory Filter SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability.MacroFlankGateChart
open ForwardPhase

/-- The selected phase, the spectral rank and all source fees are
consumed in one weighted KS derivative on this same physical chart. -/
theorem paid_derivative {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {j : PhysicalFiniteHeightLayer φ hφ} (w : MacroFlankGateChart j)
    {Φ : ℝ→ℝ} {Ct h : ℝ} (f : RitzModeLedger.FrozenReference Φ Ct)
    (v1 : 1≤w.V) (big : 1≤w.rad) (hp : 0<h) (wide : 40*h*w.V≤w.rad)
    (ap : 0<w.start) (lu : w.l≤w.u)
    (lip : LipschitzOnWith ⟨w.V,zero_le_one.trans v1⟩ (fun t=>w.Y (t-w.s)) (Icc w.start w.stop))
    (Ka : ℝ≥0) (jump : LipschitzOnWith Ka w.A (Icc w.start w.stop))
    (cap : ∀ t∈Icc w.start w.stop,∀ x,|x-w.lab t|≤2*w.rad → |physicalKSHeightSlope φ hφ t x-j.speed|≤w.V)
    (ξ : ℝ→ℝ) (sel : w.Selected Φ ξ) (err : ℝ→ℝ) {ν δ : ℝ} :
    (∀ᵐ t ∂volume.restrict (Ioc w.start w.stop),w.floor/2<w.A t →
      let k:=(w.A t)^(1/3:ℝ)
      let ψ:=macroFlankShapeCutoff w.rad (w.lab t)
      let U:=physicalKSHeightSlope φ hφ t
      let S:=fun x=>w.mid t+w.A t*Φ (k*(x-ξ t))
      let Y:=ψ*(U-S)
      let C:=w.curvature Φ ξ t
      let L:=macroFlankAmplitudeGate w.floor (w.A t)
      ∃ rank:ℝ,(ν+δ)*C≤(∫ x in w.pre..w.post,(iteratedDeriv 2 Y x)^2+deriv S x*(Y x)^2/2)+rank ∧
        L*rawShapeFee ψ U S (w.mid t) (ξ t) k (deriv w.mid t) (deriv w.A t) (deriv w.lab t) rank w.pre w.post Φ≤err t+L*(δ*C)) →
    ∀ᵐ t ∂volume.restrict (Ioc w.start w.stop),w.floor/2<w.A t →
      macroFlankAmplitudeGate w.floor (w.A t)*(deriv (w.energy Φ) t+ν*w.curvature Φ ξ t)≤err t := by
  intro costs
  have der:=w.physical_differential f v1 big hp wide ap lu lip Ka jump cap
  filter_upwards [der,costs,ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (Measure.ae_ne (volume:Measure ℝ) w.stop)] with t D F ht endp
  intro act
  have touch:=(sel.2.2.2 t ⟨ht.1,lt_of_le_of_ne ht.2 endp⟩ act).1
  obtain ⟨rank,spec,fee⟩:=F act
  have raw:=D act (ξ t) (ν+δ) rank touch spec
  have pay:=(mul_le_mul_of_nonneg_left raw (show 0≤macroFlankAmplitudeGate w.floor (w.A t) from le_max_left ..)).trans fee
  change macroFlankAmplitudeGate w.floor (w.A t)*(deriv (w.energy Φ) t+(ν+δ)*w.curvature Φ ξ t)≤err t+macroFlankAmplitudeGate w.floor (w.A t)*(δ*w.curvature Φ ξ t) at pay
  linarith only [pay]
end KS.Stability.MacroFlankGateChart
