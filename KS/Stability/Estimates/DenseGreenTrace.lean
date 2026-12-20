import KS.Stability.Clamped.PhysicalGreenTrace
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}
theorem green_trace_of_dense_weak_data (A : GreenFamily T) (w : TimeInterval T → CellL2)
    (f : CellL2) (h0 : w ⟨0,le_rfl,T.property⟩=f) (hw : ∀ q,Continuous (fun t => inner ℝ (w t) q))
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ t,‖w t‖ ≤ B)
    (H : ∀ (q : C(ℝ,ℝ)) (t : TimeInterval T),inner ℝ (cellResolvent (w t)-cellResolvent f) (cellRestrict q)=
      ∫ r in (0:ℝ)..t.val, inner ℝ (w (projIcc 0 T.val T.property r))
        (A (projIcc 0 T.val T.property r) (cellRestrict q))) : GreenTrace A w f := by
  let : SecondCountableTopology CellL2 := cell_second_countable
  let θ := projIcc 0 T.val T.property
  obtain ⟨_,hI⟩ := adjoint_force A (fun r => w (θ r)) (fun q => (hw q).comp continuous_projIcc) B (fun r => hb (θ r))
  refine ⟨h0,hw,⟨B,hB,hb⟩,hI,fun t => ?_⟩
  exact resolvent_integral_of_dense cellRestrict cell_restrict_dense (fun r => A (θ r))
    (fun r => w (θ r)) _ t.val t.property.1 (hI 0 t.val) (fun q => H q t)
end KS.Stability