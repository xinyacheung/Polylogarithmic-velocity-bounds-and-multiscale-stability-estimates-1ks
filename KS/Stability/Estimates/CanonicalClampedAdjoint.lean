import KS.Stability.PhysicalSpace.ActualEndpointPair
import KS.Stability.Estimates.ChronologicalForceCancellation
import KS.Stability.Estimates.CanonicalClampedPropagator
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}
theorem actual_clamped_pair_conserved (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (s : ℝ) (hs : 0<s) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t) (v e M : ℝ) (f g : CellL2)
    (W : ClampedEvolution φ hφ s l d v e M f) (V : ReverseClampedEvolution φ hφ s l d v e M g) :
    inner ℝ (W.path ⟨T.val,T.property,le_rfl⟩) g=inner ℝ f (V.physicalPath ⟨0,le_rfl,T.property⟩) := by
  obtain ⟨bf,cf,HF⟩ := clamped_lower_coefficients φ hφ s hs l d hd v e
  obtain ⟨br,cr,HR⟩ := reverse_lower_coefficients φ hφ s hs l d hd v e
  exact actual_endpoint_pair φ hφ s hs l d hd v e M f g W V _ _
    (forward_chronological_form φ hφ s l d hd v e M f W bf cf HF).1
    (reverse_chronological_form φ hφ s l d hd v e M g V br cr HR).1
    (actual_chronological_force_pair_eq φ hφ s hs l d hd v e M f g W V bf cf br cr HF HR)

/-- Every actual reverse energy solution evaluates at the initial physical
time to the Hilbert adjoint of the SAME canonical forward terminal map. -/
theorem canonical_clamped_adjoint (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (s : ℝ) (hs : 0<s) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t) (v e M : ℝ)
    (hM : ∀ t : TimeInterval T,∀ y ∈ Icc (0:ℝ) 1,
      deriv (physicalKSHeightSlope φ hφ (s+t.val)) (l t+d t*y) ≤ M) :
    ∃ S : CellL2 →L[ℝ] CellL2,
      (∀ f (W : ClampedEvolution φ hφ s l d v e M f),S f=W.path ⟨T.val,T.property,le_rfl⟩) ∧
      (∀ g (V : ReverseClampedEvolution φ hφ s l d v e M g),
        ContinuousLinearMap.adjoint S g=V.physicalPath ⟨0,le_rfl,T.property⟩) ∧
      ‖S‖≤Real.sqrt (Real.exp ((1+M)*T.val)) := by
  let t : TimeInterval T := ⟨T.val,T.property,le_rfl⟩
  obtain ⟨S,HS,HB⟩ := canonical_clamped_propagator φ hφ s hs l d hd v e M hM
  refine ⟨S t,fun f W => HS f W t,?_,HB t⟩
  intro g V
  apply ext_inner_left ℝ
  intro f
  obtain ⟨W⟩ := actual_clamped_energy_solution φ hφ s hs l d hd v e M hM f
  rw [ContinuousLinearMap.adjoint_inner_right,HS f W t]
  exact actual_clamped_pair_conserved φ hφ s hs l d hd v e M f g W V
end KS.Stability