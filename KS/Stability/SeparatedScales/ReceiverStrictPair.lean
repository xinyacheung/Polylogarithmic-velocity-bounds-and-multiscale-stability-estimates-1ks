import KS.Stability.SeparatedScales.ReceiverNativeFunding
import KS.Stability.SeparatedScales.ReceiverStrictFit
import KS.Stability.Estimates.StrictPairFromMarkedSchedule
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- The remaining positive-gate differential inequality for one fixed true
reference implies the unbounded-time low-slope stability target. -/
theorem separated_scale_receiver_strict_pair {Φ:ℝ→ℝ} {Ct:ℝ} (Fro:RitzModeLedger.FrozenReference Φ Ct) :
    ∃ B₀ B J Bg:ℝ,1≤B₀ ∧ 1≤B ∧ 1≤J ∧ 1≤Bg ∧
    ∀ {f g ν:ℝ},0≤f → 0≤g → 0<ν → SeparatedLivePrice Φ B₀ B J Bg f g ν →
    ∀ R:ℝ≥0,∃ C β:ℝ,0<C ∧ 0≤β ∧ ∀ (T:ℝ≥0) (V W:RealH3),
      ‖h1D1 (h3ToH1 V.val)‖≤(R:ℝ) → ‖h1D1 (h3ToH1 W.val)‖≤(R:ℝ) →
      ∀ t:TimeInterval T,h2N2 (h3D1ToH2 (finiteH3HeightSolutionMap T V t)-h3D1ToH2 (finiteH3HeightSolutionMap T W t))≤
        C*Real.exp (β*t.val)*h2N2 (h3D1ToH2 (V.val-W.val)) := by
  obtain ⟨B₀,B,J,Bg,b0,bp,jp,bgp,funds⟩:=separated_scale_receiver_native_funding Fro
  refine ⟨B₀,B,J,Bg,b0,bp,jp,bgp,?_⟩
  intro f g ν fp gp np pay R
  obtain ⟨Γ,L,gp',lp,strict⟩:=strict_pair_from_marked_schedule R
  obtain ⟨C₀,cp,N,funded⟩:=funds gp' fp gp np pay
  obtain ⟨ε,ep,em,F,_,fit⟩:=separated_scale_receiver_strict_fit (D:=(100000000000000:ℝ)) Fro (by norm_num) (by norm_num) gp' (zero_le_one.trans lp) cp
  apply strict
  refine ⟨ε,max N F,ep,em,?_⟩
  intro φ hφ low V₀ i A V T W v1 high w dur strip deep
  obtain ⟨o,os⟩:=strip
  exact fit V₀ i v1 ((le_max_right ..).trans high) w dur o os deep (funded (by norm_num) ((le_max_left ..).trans high) w o)

/-- Instantiation with the measured forward curvature fraction. The constants
in the physical price may depend on the previously fixed short-layer caps. -/
theorem separated_scale_receiver_strict_pair_from_supplier {Φ:ℝ→ℝ} {Ct:ℝ} (Fro:RitzModeLedger.FrozenReference Φ Ct)
    (source:∀ B₀ B J Bg:ℝ,1≤B₀ → 1≤B → 1≤J → 1≤Bg → ∃ f g:ℝ,0≤f ∧ 0≤g ∧
      SeparatedLivePrice Φ B₀ B J Bg f g (19/200)) :
    ∀ R:ℝ≥0,∃ C β:ℝ,0<C ∧ 0≤β ∧ ∀ (T:ℝ≥0) (V W:RealH3),
      ‖h1D1 (h3ToH1 V.val)‖≤(R:ℝ) → ‖h1D1 (h3ToH1 W.val)‖≤(R:ℝ) →
      ∀ t:TimeInterval T,h2N2 (h3D1ToH2 (finiteH3HeightSolutionMap T V t)-h3D1ToH2 (finiteH3HeightSolutionMap T W t))≤
        C*Real.exp (β*t.val)*h2N2 (h3D1ToH2 (V.val-W.val)) := by
  obtain ⟨B₀,B,J,Bg,b0,bp,jp,bgp,all⟩:=separated_scale_receiver_strict_pair Fro
  obtain ⟨f,g,fp,gp,price⟩:=source B₀ B J Bg b0 bp jp bgp
  exact all fp gp (by norm_num) price

end KS.Stability
