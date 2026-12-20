import KS.Stability.Clamped.CurvatureSlicesTransferTraces
import KS.Stability.Clamped.Multiplication

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

/-- Restriction of a smooth whole-line cutoff to the reference cell. Its
extension outside the cell is used only for testing, not as background data. -/
noncomputable def cellMulC (q : C(ℝ,ℝ)) : CellL2 →L[ℝ] CellL2 :=
  cellMultiplier ⟨fun y => q y.val,q.continuous.comp continuous_subtype_val⟩

theorem cell_mulC_ae (q : C(ℝ,ℝ)) (z : CellL2) :
    cellMulC q z =ᵐ[cellMeasure] fun x => q x*z x := by
  filter_upwards [cell_product_ae
      ⟨fun y => q y.val,q.continuous.comp continuous_subtype_val⟩ z,
    ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with x hx hm
  change cellProduct _ z x=q x*z x
  rw [hx]
  change q (projIcc 0 1 zero_le_one x).val*z x=q x*z x
  rw [projIcc_of_mem zero_le_one ⟨hm.1.le,hm.2⟩]

theorem cell_mulC_inner (q : C(ℝ,ℝ)) (z : CellL2) (g : C(ℝ,ℝ)) :
    inner ℝ (cellMulC q z) (cellRestrict g)=
      inner ℝ z (cellRestrict (q*g)) := by
  rw [cell_inner_from_reps (cell_mulC_ae q z).symm (cell_restrict_ae g).symm,
    cell_inner_from_reps (x := z) EventuallyEq.rfl (cell_restrict_ae (q*g)).symm]
  apply intervalIntegral.integral_congr
  intro x hx
  change (q x*z x)*g x=z x*(q x*g x)
  ring

theorem zero_trace_derivative_add {p dp q dq : CellL2}
    (hp : CellZeroTraceDerivative p dp) (hq : CellZeroTraceDerivative q dq) :
    CellZeroTraceDerivative (p+q) (dp+dq) := by
  intro g dg hd
  rw [inner_add_left,inner_add_left,hp g dg hd,hq g dg hd]
  ring

/-- Cutoff product rule with no endpoint loss. Only the genuine first weak
derivative is differentiated; neither the curvature nor the cutoff has a
fictitious classical representative assumption. -/
theorem zero_trace_derivative_mul {p dp : CellL2}
    (hp : CellZeroTraceDerivative p dp) (q dq : C(ℝ,ℝ))
    (hq : ∀ x, HasDerivAt q (dq x) x) :
    CellZeroTraceDerivative (cellMulC q p)
      (cellMulC q dp+cellMulC dq p) := by
  intro g dg hg
  have hprod : ∀ x, HasDerivAt (q*g) ((dq*g+q*dg) x) x := by
    intro x
    exact (hq x).mul (hg x)
  have H := hp (q*g) (dq*g+q*dg) hprod
  rw [map_add,inner_add_right] at H
  rw [inner_add_left,cell_mulC_inner,cell_mulC_inner,cell_mulC_inner]
  linarith

/-- Full H² cutoff identity, including both value and derivative zero traces
at the two endpoints. This is the spatial input for transferring a child
clamped path by zero extension to a mother cell. -/
theorem zero_trace_jet_mul {p dp ddp : CellL2}
    (hp : CellZeroTraceJet p dp ddp) (q dq ddq : C(ℝ,ℝ))
    (hq : ∀ x, HasDerivAt q (dq x) x) (hdq : ∀ x, HasDerivAt dq (ddq x) x) :
    CellZeroTraceJet (cellMulC q p)
      (cellMulC q dp+cellMulC dq p)
      (cellMulC q ddp+(2:ℝ) • cellMulC dq dp+cellMulC ddq p) := by
  refine ⟨zero_trace_derivative_mul hp.1 q dq hq,?_⟩
  have H := zero_trace_derivative_add
    (zero_trace_derivative_mul hp.2 q dq hq)
    (zero_trace_derivative_mul hp.1 dq ddq hdq)
  have he : (cellMulC q ddp+cellMulC dq dp)+
      (cellMulC dq dp+cellMulC ddq p)=
      cellMulC q ddp+(2:ℝ) • cellMulC dq dp+cellMulC ddq p := by
    rw [two_smul]
    abel
  rwa [he] at H

variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ) = h1ToL2 φ}
  {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}

/-- A single exceptional time set suffices for every C² cutoff. The input
path and curvature are exactly those in W.curvatureIdentity. -/
theorem clamped_curvature_cutoff_jet
    (W : ClampedEvolution φ hφ s l d v e M f) :
    ∀ᵐ r ∂timeMeasure T, ∀ q dq ddq : C(ℝ,ℝ),
      (∀ x, HasDerivAt q (dq x) x) → (∀ x, HasDerivAt dq (ddq x) x) →
      let p := W.path (projIcc 0 T.val T.property r)
      let dp := cellVolterra (W.curvature r)
      CellZeroTraceJet (cellMulC q p)
        (cellMulC q dp+cellMulC dq p)
        (cellMulC q (W.curvature r)+(2:ℝ) • cellMulC dq dp+cellMulC ddq p) := by
  filter_upwards [clamped_curvature_zero_trace_jet W] with r hr
  intro q dq ddq hq hdq
  exact zero_trace_jet_mul hr q dq ddq hq hdq

end KS.Stability
