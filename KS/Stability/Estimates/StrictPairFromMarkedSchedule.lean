import KS.Stability.Estimates.StrictPairFromPhysicalFlankOccurrence
import KS.Stability.Flanks.MacroMarkedPhysicalOccurrence
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- The tube multiplier and rough price are chosen first. A measured
fit may then choose its own IMS reserve and amplitude floor, with
no circularity and with the original low-norm all-time conclusion. -/
theorem strict_pair_from_marked_schedule (R : ℝ≥0) :
    let κ : ℝ:=1/10000000000
    let α : ℝ:=3/10000000000
    let d : ℝ:=100000000000000
    ∃ Γ B : ℝ,1≤Γ ∧ 1≤B ∧
    ((∃ ε F : ℝ,0<ε ∧ 4*ε≤1/4 ∧
      ∀ φ hφ,‖h1D1 φ‖≤(R:ℝ) → ∀ V₀ i,let A:=scaleAmplitude V₀ (κ/2000)
      let V:=A i
      let T:=(V^(-(1/3:ℝ)))^4*V^(3/4:ℝ)*V^((1/2:ℝ)/3000)
      let W:=4096*Γ*(V*T)
      1≤V₀ → F≤V → ∀ w : JointWallPhysicalReceiverWindow φ hφ A i d α,w.b-w.a=T →
      (∃ o : ℝ,∀ s∈Icc w.a w.b,∀ x∈Icc (w.L s) (w.L s+w.D s),
        |x-(o+(w.history (Fin.last i)).layer.speed*s)|≤3*W) →
      (∀ s∈Ioo w.a w.b,∀ x∈Ioo (w.L s) (w.L s+w.D s),let j:=(w.history (Fin.last i)).layer
        j.age*V^(2-κ)/2≤j.bareObservation 0 0 s x) →
      MacroMarkedPhysicalFit w Γ B ε) →
    ∃ C β : ℝ,0<C ∧ 0≤β ∧ ∀ (T : ℝ≥0) (V W : RealH3),
      ‖h1D1 (h3ToH1 V.val)‖≤(R:ℝ) → ‖h1D1 (h3ToH1 W.val)‖≤(R:ℝ) →
      ∀ t : TimeInterval T,h2N2 (h3D1ToH2 (finiteH3HeightSolutionMap T V t)-h3D1ToH2 (finiteH3HeightSolutionMap T W t))≤
        C*Real.exp (β*t.val)*h2N2 (h3D1ToH2 (V.val-W.val))) := by
  intro κ α d
  obtain ⟨Γ,L,gp,_,pair⟩:=strict_pair_from_physical_flank_occurrence_at_floor R
  obtain ⟨B,bp,occ⟩:=macro_marked_physical_occurrence_uniform Γ d gp (by norm_num [d]) (by norm_num [d])
  refine ⟨Γ,B,gp,bp,?_⟩
  rintro ⟨ε,F,ep,small,fit⟩
  obtain ⟨K,_,H⟩:=occ ep small
  apply pair (max L (max F K)) (le_max_left ..)
  intro φ hφ low V₀ n A V T V1 high
  have fV : F≤V:=(le_max_left ..).trans ((le_max_right ..).trans high)
  have kV : K≤V:=(le_max_right ..).trans ((le_max_right ..).trans high)
  exact H V₀ n V1 kV (fit φ hφ low V₀ n V1 fV)
end KS.Stability
