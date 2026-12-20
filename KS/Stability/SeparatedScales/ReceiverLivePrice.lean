import KS.Stability.SeparatedScales.ReceiverFundedLives
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Remaining forward differential inequality on an original live chart.
The template, cutoff, phase, physical layer, label path and both platform
functions are fixed before the time integration. -/
def SeparatedLivePrice (Φ:ℝ→ℝ) (B₀ B J Bg f g ν:ℝ) : Prop :=
  ∀ᶠ V:ℝ in atTop,
  let h:=(V^(-(1/3:ℝ)))^4*V^(3/4:ℝ)
  let T:=h*V^(1/6000:ℝ)
  let rad:=h*V*V^(1/12000:ℝ)
  ∀ {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ} {D α:ℝ},1≤D →
  ∀ p:HLProtectedReceiver φ hφ V D α,∀ last∈Icc p.start p.finish,∀ X,|X-p.center last|≤3*p.width →
  let j:=p.layer
  let s:=last-2*T
  ∀ short:PhysicalFiniteHeightLayer φ hφ,
  MacroFlankClosedSlope short (J*V^(4/3:ℝ)) →
  MacroFlankShortSource j short s last h V (B₀*V^(2-1/1000:ℝ)) (J*V^(4/3:ℝ)) →
  ∀ rp:0<rad, ∀ (Y:ℝ→ℝ) (l u:ℝ) (sides:Bool→ℝ→ℝ),
  let w:MacroFlankGateChart j:=⟨Y,s,l,u,V,rad,rp⟩
  T≤l → ∀ lu:l≤u,u≤2*T → (∀ a∈Icc 0 (2*T),∀ b∈Icc 0 (2*T),|Y a-Y b|≤V*|a-b|) →
  actualFiniteMarkerVelocity (fun q=>physicalKSGalileanHeight φ hφ j.speed j.epoch (s+q)) j.u j.v h (2*T) Y →
  MacroFlankWindowVariance j Y s l u V h T rad B lu →
  (∀ q∈Icc l u,
    (j.u+(5*h+q)*V<j.u+2*j.age*V-V*q ∧ j.v-2*j.age*V+V*q<j.v-(5*h+q)*V) ∧
    (j.u+2*j.age*V≤Y q-4*rad-2*h*V-V*q ∧ Y q+4*rad+2*h*V+V*q≤j.v-2*j.age*V) ∧
    MacroFlankRealWingOscillation j (s+q) (Y q) V h rad) →
  (∀ side:Bool,let sign:ℝ:=if side then 1 else -1
    MacroFlankPlatform j Y (sides side) s l u h rad sign ∧
    MacroFlankPlatformRegular j Y (sides side) s l u V h rad sign ∧
    macroFlankVarianceIntegral j Y (sides side) s l u V h rad sign≤B*T*rad*V^(2-2/24000:ℝ)) →
  MacroFlankGateComparison j Φ Y (sides false) (sides true) s l u V h T rad Bg B →
  ∀ ξ:ℝ→ℝ,w.Selected Φ ξ →
  ∀ᵐ τ ∂volume.restrict (Ioc w.start w.stop),w.floor/2<w.A τ →
    macroFlankAmplitudeGate w.floor (w.A τ)*(deriv (w.energy Φ) τ+ν*w.curvature Φ ξ τ)≤
      w.price h f g (sides false) (sides true) τ

end KS.Stability
