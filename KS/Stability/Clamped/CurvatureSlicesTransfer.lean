import KS.Stability.Clamped.CurvatureSlicesTransferDual
import KS.Stability.Clamped.CurvatureSlicesUniform

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology
namespace KS.Stability
variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ) = h1ToL2 φ}
  {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}

/-- The double left Volterra primitive is the originally constructed path,
on the same common null set supplied by the unrestricted C² tests. -/
theorem clamped_curvature_double_volterra
    (W : ClampedEvolution φ hφ s l d v e M f) :
    ∀ᵐ r ∂timeMeasure T,
      cellVolterra (cellVolterra (W.curvature r))=
        W.path (projIcc 0 T.val T.property r) := by
  filter_upwards [clamped_curvature_slices_uniform_test W] with r hr
  apply ext_inner_right ℝ
  intro z
  apply cell_restrict_dense.induction_on
    (p := fun z => inner ℝ (cellVolterra (cellVolterra (W.curvature r))) z=
      inner ℝ (W.path (projIcc 0 T.val T.property r)) z) z
    (isClosed_eq (by fun_prop) (by fun_prop))
  intro q
  let g := cellRightPrimitiveC (cellRightPrimitiveC q)
  obtain ⟨hg,hd,_,_⟩ := right_double_primitive_jets q
  have hq : (cellRestrict q : ℝ → ℝ) =ᵐ[cellMeasure] iteratedDeriv 2 (g : ℝ → ℝ) := by
    rw [hd]; exact cell_restrict_ae q
  exact (volterra_sq_duality (W.curvature r) q).trans
    (hr g hg (cellRestrict g) (cellRestrict q) (cell_restrict_ae g) hq)

end KS.Stability
