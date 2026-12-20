import KS.Stability.Clamped.ReverseZeroExtensionC1
import KS.Stability.Clamped.ReverseGreen
import KS.Stability.Clamped.CurvatureSlicesTransferExtend

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

/-- An unrestricted first-order weak identity determines the actual left
Volterra primitive. No arbitrary representative is assigned endpoint values. -/
theorem zero_derivative_eq_volterra {p dp : CellL2}
    (H : CellZeroTraceDerivative p dp) : p=cellVolterra dp := by
  apply ext_inner_right ℝ
  intro z
  apply cell_restrict_dense.induction_on
    (p := fun z => inner ℝ p z=inner ℝ (cellVolterra dp) z) z
    (isClosed_eq (by fun_prop) (by fun_prop))
  intro q
  have ht := H (cellRightPrimitiveC q) (-q) (right_primitive_deriv q)
  rw [map_neg,inner_neg_right] at ht
  rw [volterra_duality]
  exact neg_injective ht

theorem zero_derivative_mass {p dp : CellL2}
    (H : CellZeroTraceDerivative p dp) :
    inner ℝ dp (cellRestrict cellOneC)=0 := by
  have ht := H cellOneC 0 (fun x => hasDerivAt_const x (1:ℝ))
  rw [map_zero,inner_zero_right] at ht
  linarith

/-- Concrete full-line representatives of the SAME weak jet. The endpoint
zeros are classical zeros, and the bound has absolute constant one in each slot. -/
structure C1ZeroExtension (p dp z : CellL2) : Prop where
  valueRep : p =ᵐ[cellMeasure] jetRep z
  derivativeRep : dp =ᵐ[cellMeasure] jetDRep z
  regular : ContDiff ℝ 1 (jetRep z : ℝ → ℝ)
  derivative : ∀ x, HasDerivAt (jetRep z) (jetDRep z x) x
  outside : ∀ x, x ≤ 0 ∨ 1 ≤ x → jetRep z x=0 ∧ jetDRep z x=0
  valueBound : ∀ x, ‖jetRep z x‖ ≤ ‖z‖
  derivativeBound : ∀ x, ‖jetDRep z x‖ ≤ ‖z‖

theorem zero_trace_jet_C1 {p dp z : CellL2}
    (H : CellZeroTraceJet p dp z) : C1ZeroExtension p dp z := by
  have hdp := zero_derivative_eq_volterra H.2
  have hp := zero_derivative_eq_volterra H.1
  have hz := zero_derivative_mass H.2
  have hj : inner ℝ (cellVolterra z) (cellRestrict cellOneC)=0 := by
    rw [← hdp]; exact zero_derivative_mass H.1
  refine ⟨?_,?_,jet_rep_C1 z,jet_rep_derivative z,?_,
    jet_rep_bound z hz hj,jet_drep_bound z⟩
  · rw [hp,hdp]; exact jet_rep_ae z
  · rw [hdp]; exact jet_drep_ae z
  · intro x hx
    rcases hx with hx | hx
    · exact ⟨jet_rep_left z hx,jet_drep_left z hx⟩
    · exact ⟨jet_rep_right z hz hj hx,jet_drep_right z hz hx⟩

/-- Independent spatial evaluation points express the sum of the two uniform
bounds, rather than a bound only at a shared point. -/
theorem C1ZeroExtension.uniform_sum {p dp z : CellL2}
    (H : C1ZeroExtension p dp z) (x y : ℝ) :
    ‖jetRep z x‖+‖jetDRep z y‖ ≤ 2*‖z‖ := by
  have h1 := H.valueBound x
  have h2 := H.derivativeBound y
  linarith

/-- Every C² cutoff is accepted through its genuine differentiated curvature,
including the two cross terms; the original uncut curvature is not substituted. -/
theorem zero_trace_cutoff_C1 {p dp z : CellL2}
    (H : CellZeroTraceJet p dp z) (q dq ddq : C(ℝ,ℝ))
    (hq : ∀ x, HasDerivAt q (dq x) x) (hdq : ∀ x, HasDerivAt dq (ddq x) x) :
    C1ZeroExtension (cellMulC q p)
      (cellMulC q dp+cellMulC dq p)
      (cellMulC q z+(2:ℝ) • cellMulC dq dp+cellMulC ddq p) :=
  zero_trace_jet_C1 (zero_trace_jet_mul H q dq ddq hq hdq)

/-- Direction-free spatial reconstruction on one common full-measure time set. -/
theorem CurvaturePath.zero_trace_jet {T : ℝ≥0} (W : CurvaturePath T) :
    ∀ᵐ r ∂timeMeasure T,
      CellZeroTraceJet (W.path (projIcc 0 T.val T.property r))
        (cellVolterra (W.curvature r)) (W.curvature r) := by
  filter_upwards [W.uniform_test] with r hr
  have hd : cellVolterra (cellVolterra (W.curvature r))=
      W.path (projIcc 0 T.val T.property r) := by
    apply ext_inner_right ℝ
    intro z
    apply cell_restrict_dense.induction_on
      (p := fun z => inner ℝ (cellVolterra (cellVolterra (W.curvature r))) z=
        inner ℝ (W.path (projIcc 0 T.val T.property r)) z) z
      (isClosed_eq (by fun_prop) (by fun_prop))
    intro q
    let g := cellRightPrimitiveC (cellRightPrimitiveC q)
    obtain ⟨hg,hg2,_,_⟩ := right_double_primitive_jets q
    have hq : (cellRestrict q : ℝ → ℝ) =ᵐ[cellMeasure] iteratedDeriv 2 (g : ℝ → ℝ) := by
      rw [hg2]; exact cell_restrict_ae q
    exact (volterra_sq_duality (W.curvature r) q).trans
      (hr g hg (cellRestrict g) (cellRestrict q) (cell_restrict_ae g) hq)
  let a : C(ℝ,ℝ) := ⟨fun x => 1-x,continuous_const.sub continuous_id⟩
  have Hright : cellRightPrimitiveC cellOneC=a := by
    ext x
    change (∫ y in (0:ℝ)..1,(1:ℝ))-(∫ y in (0:ℝ)..x,(1:ℝ))=1-x
    simp
  have h0 : ((0:CellL2) : ℝ → ℝ) =ᵐ[cellMeasure]
      iteratedDeriv 2 (cellOneC : ℝ → ℝ) := by
    filter_upwards [Lp.coeFn_zero ℝ 2 cellMeasure] with x hx
    simpa [cellOneC,iteratedDeriv_const] using hx
  have h1 : ((0:CellL2) : ℝ → ℝ) =ᵐ[cellMeasure]
      iteratedDeriv 2 (a : ℝ → ℝ) := by
    filter_upwards [Lp.coeFn_zero ℝ 2 cellMeasure] with x hx
    simpa [a,iteratedDeriv_succ,iteratedDeriv_zero] using hx
  have hmass := hr cellOneC contDiff_const _ 0 (cell_restrict_ae _) h0
  have hmoment := hr a (contDiff_const.sub contDiff_id) _ 0 (cell_restrict_ae _) h1
  rw [inner_zero_right] at hmass hmoment
  have hj : inner ℝ (cellVolterra (W.curvature r)) (cellRestrict cellOneC)=0 := by
    rw [volterra_duality,Hright]; exact hmoment
  rw [← hd]
  exact ⟨volterra_zero_trace _ hj,volterra_zero_trace _ hmass⟩

theorem CurvaturePath.zero_extension_C1 {T : ℝ≥0} (W : CurvaturePath T) :
    ∀ᵐ r ∂timeMeasure T,
      C1ZeroExtension (W.path (projIcc 0 T.val T.property r))
        (cellVolterra (W.curvature r)) (W.curvature r) := by
  filter_upwards [W.zero_trace_jet] with r hr
  exact zero_trace_jet_C1 hr

theorem forward_zero_extension_C1 {T : ℝ≥0} {φ : H1}
    {hφ : star (h1ToL2 φ)=h1ToL2 φ} {s : ℝ} {l d : C(TimeInterval T,ℝ)}
    {v e M : ℝ} {f : CellL2} (W : ClampedEvolution φ hφ s l d v e M f) :
    ∀ᵐ r ∂timeMeasure T,
      C1ZeroExtension (W.path (projIcc 0 T.val T.property r))
        (cellVolterra (W.curvature r)) (W.curvature r) := by
  filter_upwards [clamped_curvature_zero_trace_jet W] with r hr
  exact zero_trace_jet_C1 hr

theorem reverse_zero_extension_C1 {T : ℝ≥0} {φ : H1}
    {hφ : star (h1ToL2 φ)=h1ToL2 φ} {s : ℝ} {l d : C(TimeInterval T,ℝ)}
    {v e M : ℝ} {g : CellL2} (W : ReverseClampedEvolution φ hφ s l d v e M g) :
    ∀ᵐ r ∂timeMeasure T,
      C1ZeroExtension (W.agePath (projIcc 0 T.val T.property r))
        (cellVolterra (W.ageCurvature r)) (W.ageCurvature r) :=
  W.toCurvaturePath.zero_extension_C1

/-- The selected classical functions represent the pre-existing whole-line
zero extensions, with respect to Lebesgue measure, not merely on the cell. -/
theorem C1ZeroExtension.whole_line_ae {p dp z : CellL2}
    (H : C1ZeroExtension p dp z) :
    cellZeroExtend p =ᵐ[volume] jetRep z ∧
      cellZeroExtend dp =ᵐ[volume] jetDRep z := by
  have hp : ∀ᵐ x ∂volume, x ∈ Ioc (0:ℝ) 1 → p x=jetRep z x :=
    (ae_restrict_iff' measurableSet_Ioc).mp H.valueRep
  have hdp : ∀ᵐ x ∂volume, x ∈ Ioc (0:ℝ) 1 → dp x=jetDRep z x :=
    (ae_restrict_iff' measurableSet_Ioc).mp H.derivativeRep
  have Hboth : ∀ᵐ x ∂volume,
      cellZeroExtend p x=jetRep z x ∧
      cellZeroExtend dp x=jetDRep z x := by
    filter_upwards [hp,hdp] with x hx hdx
    by_cases hi : x ∈ Ioc (0:ℝ) 1
    · simp only [cellZeroExtend,indicator_of_mem hi]
      exact ⟨hx hi,hdx hi⟩
    · have ho : x ≤ 0 ∨ 1 ≤ x := by
        by_cases h0 : x ≤ 0
        · exact Or.inl h0
        · exact Or.inr (le_of_not_ge (fun h1 => hi ⟨lt_of_not_ge h0,h1⟩))
      obtain ⟨hv,hd⟩ := H.outside x ho
      simp only [cellZeroExtend,indicator_of_notMem hi,hv,hd,and_self]
  exact ⟨Hboth.mono fun _ h => h.1,Hboth.mono fun _ h => h.2⟩

end KS.Stability
