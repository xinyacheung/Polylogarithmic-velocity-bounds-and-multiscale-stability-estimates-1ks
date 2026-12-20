import KS.Stability.Clamped.PhysicalExponentialForm
import KS.Stability.Estimates.NestedGenuineWeakShell
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Moving affine coordinates relative to the chosen physical observation
speed u. This is purely the coordinate velocity divided by the width. -/
noncomputable def chartRelativeSpeed (v e u d : ℝ) : C(ℝ,ℝ) :=
  ⟨fun y => (v+e*y-u)/d,by fun_prop⟩
theorem chart_transport_cancel {p dp z : CellL2} (H : CellZeroTraceJet p dp z)
    (v e u d β : ℝ) :
    let b := chartRelativeSpeed v e u d
    let X := cellExp β p
    inner ℝ (cellExp (2*β) p) (cellMulC b dp)+(e/(2*d))*‖X‖^2+
      β*inner ℝ X (cellMulC b X)=0 := by
  intro b X
  let db := ContinuousMap.const ℝ (e/d)
  have hb (y : ℝ) : HasDerivAt b (db y) y := by
    simpa [b,db,chartRelativeSpeed] using
      (((((hasDerivAt_id y).const_mul e).const_add v).sub_const u).div_const d)
  let Y := cellExp β dp+β • X
  have hh := exp_zero_trace_jet H β
  have h := two_zero_jets_drift_pair hh hh b db hb
  change inner ℝ X (cellMulC b Y)= -inner ℝ X (cellMulC b Y+cellMulC db X) at h
  simp only [db,mulC_const,inner_add_right,inner_smul_right,real_inner_self_eq_norm_sq,Y,map_add,map_smul] at h
  let br : CellCoeffs := ⟨fun y => b y.val,b.continuous.comp continuous_subtype_val⟩
  have he : inner ℝ (cellExp (2*β) p) (cellMulC b dp)=
      inner ℝ X (cellMulC b (cellExp β dp)) := exp_drift_identity β br p dp
  rw [he,show e/(2*d)=e/d/2 by ring]
  linarith only [h]
end KS.Stability