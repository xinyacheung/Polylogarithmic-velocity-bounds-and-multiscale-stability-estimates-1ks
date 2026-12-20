import KS.Stability.PhysicalSpace.NestedPairTraces
import KS.Stability.Estimates.BoundaryFormIntegral
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}
theorem physical_nested_endpoints (D : NestedWallFamily T) (C : CellL2 →L[ℝ] CellL2)
    (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (s : ℝ) (hs : 0<s)
    (vc ec Mc vm em Mm : ℝ) (f g : CellL2)
    (W : ClampedEvolution φ hφ s D.childLeft D.childWidth vc ec Mc f)
    (V : ReverseClampedEvolution φ hφ s D.motherLeft D.motherWidth vm em Mm g)
    (F G Q P : Lp CellL2 2 (volume : Measure ℝ)) (H : ℝ → ℝ)
    (hi : IntervalIntegrable H volume 0 T.val) :
    let θ := projIcc 0 T.val T.property
    let E := fun r => inner ℝ (D.forward (θ r) (C (W.path (θ r)))) (V.physicalPath (θ r))
    (∀ a b : ℝ,0<a → a≤b → b<T.val →
      E b-E a=(∫ r in a..b,inner ℝ (F r) (Q r))-(∫ r in a..b,inner ℝ (G r) (P r))+(∫ r in a..b,H r)) →
    inner ℝ (D.forward ⟨T.val,T.property,le_rfl⟩ (C (W.path ⟨T.val,T.property,le_rfl⟩))) g -
    inner ℝ (D.forward ⟨0,le_rfl,T.property⟩ (C f)) (V.physicalPath ⟨0,le_rfl,T.property⟩) =
      ∫ r in 0..T.val,inner ℝ (F r) (Q r)-inner ℝ (G r) (P r)+H r := by
  intro θ E h
  obtain ⟨_,_,hr,ht⟩ := physical_nested_pair_traces D C φ hφ s hs vc ec Mc vm em Mm f g W V
  have K : E T.val-E 0=∫ r in 0..T.val,inner ℝ (F r) (Q r)-inner ℝ (G r) (P r)+H r := by
    rcases T.property.eq_or_lt with he|hpos
    · rw [← he,sub_self,intervalIntegral.integral_same]
    exact boundary_form_integral T.val T.property F G Q P E H (hr 0 le_rfl hpos) ht hi h
  have kT : E T.val=inner ℝ (D.forward ⟨T.val,T.property,le_rfl⟩ (C (W.path ⟨T.val,T.property,le_rfl⟩))) g := by
    dsimp only [E,θ]
    rw [projIcc_of_mem T.property ⟨T.property,le_rfl⟩]
    exact congrArg (fun y => inner ℝ (D.forward ⟨T.val,T.property,le_rfl⟩ (C (W.path ⟨T.val,T.property,le_rfl⟩))) y) V.physical_terminal
  have k0 : E 0=inner ℝ (D.forward ⟨0,le_rfl,T.property⟩ (C f)) (V.physicalPath ⟨0,le_rfl,T.property⟩) := by
    dsimp only [E,θ]
    rw [projIcc_of_mem T.property ⟨le_rfl,T.property⟩]
    exact congrArg (fun x => inner ℝ (D.forward ⟨0,le_rfl,T.property⟩ (C x)) (V.physicalPath ⟨0,le_rfl,T.property⟩)) W.initial
  exact (congrArg₂ (·-·) kT k0).symm.trans K
end KS.Stability