import KS.Stability.Estimates.NestedPhysicalIsometry
import KS.Stability.Estimates.CanonicalClampedAdjoint
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}
theorem actual_near_block_endpoints (D : NestedWallFamily T)
    (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (s : ℝ) (hs : 0<s)
    (vc ec Mc vm em Mm : ℝ) (q : C(ℝ,ℝ)) (f g : CellL2)
    (hf : cellMulC q f=f) (hg : cellMulC q g=g) :
    let t0 : TimeInterval T := ⟨0,le_rfl,T.property⟩
    let t1 : TimeInterval T := ⟨T.val,T.property,le_rfl⟩
    ∀ (W : ClampedEvolution φ hφ s D.childLeft D.childWidth vc ec Mc f)
      (Y : ClampedEvolution φ hφ s D.motherLeft D.motherWidth vm em Mm (D.forward t0 f))
      (V : ReverseClampedEvolution φ hφ s D.motherLeft D.motherWidth vm em Mm (D.forward t1 g)),
      inner ℝ (W.path t1) g-inner ℝ (Y.path t1) (D.forward t1 g) =
      inner ℝ (D.forward t1 (cellMulC q (W.path t1))) (D.forward t1 g) -
      inner ℝ (D.forward t0 (cellMulC q f)) (V.physicalPath t0) := by
  intro t0 t1 W Y V
  have hc := nested_coordinate_isometry _ _ _ _ (D.child_pos t1) (D.mother_pos t1) (D.nested t1)
    (cellMulC q (W.path t1)) g
  change inner ℝ (D.forward t1 (cellMulC q (W.path t1))) (D.forward t1 g)=_ at hc
  rw [wall_multiplier_pair,hg] at hc
  have hm := actual_clamped_pair_conserved φ hφ s hs _ _ D.mother_pos vm em Mm _ _ Y V
  rw [hf,hc]
  exact congrArg (fun z : ℝ => inner ℝ (W.path t1) g-z) hm
end KS.Stability