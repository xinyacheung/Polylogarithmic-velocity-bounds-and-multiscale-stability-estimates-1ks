import KS.Stability.Estimates.NestedPairTraces
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}
theorem physical_nested_pair_traces (D : NestedWallFamily T) (C : CellL2 →L[ℝ] CellL2)
    (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (s : ℝ) (hs : 0<s)
    (vc ec Mc vm em Mm : ℝ) (f g : CellL2)
    (W : ClampedEvolution φ hφ s D.childLeft D.childWidth vc ec Mc f)
    (V : ReverseClampedEvolution φ hφ s D.motherLeft D.motherWidth vm em Mm g) :
    let θ := projIcc 0 T.val T.property
    let E := fun r => inner ℝ (D.forward (θ r) (C (W.path (θ r)))) (V.physicalPath (θ r))
    AEStronglyMeasurable E volume ∧ (∀ a b,IntervalIntegrable E volume a b) ∧
    (∀ a : ℝ,0≤a → a<T.val → ContinuousWithinAt E (Ioi a) a) ∧ ContinuousAt E T.val := by
  obtain ⟨bf,cf,HF⟩ := clamped_lower_coefficients φ hφ s hs _ _ D.child_pos vc ec
  obtain ⟨br,cr,HR⟩ := reverse_lower_coefficients φ hφ s hs _ _ D.mother_pos vm em
  obtain ⟨A,_,hA⟩ := (physical_green_trace φ hφ s _ _ D.child_pos vc ec Mc f W bf cf HF).bounded
  obtain ⟨B,_,hB⟩ := (reverse_green_trace φ hφ s _ _ D.mother_pos vm em Mm g V br cr HR).bounded
  apply nested_pair_traces D C _ _ A B (fun r => hA _) (fun r => hB _)
    (fun q => (W.weakContinuous q).comp continuous_projIcc) (fun q => (V.physical_weakContinuous q).comp continuous_projIcc)
    (clamped_physical_right_trace φ hφ s hs _ _ D.child_pos vc ec Mc f W)
  apply ContinuousAt.comp (g := V.physicalPath)
  · change ContinuousAt V.physicalPath (projIcc 0 T.val T.property T.val)
    rw [projIcc_of_mem T.property ⟨T.property,le_rfl⟩]
    exact V.physical_terminalContinuous
  · exact continuous_projIcc.continuousAt
end KS.Stability