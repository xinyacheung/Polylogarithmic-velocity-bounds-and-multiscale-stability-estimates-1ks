import KS.Stability.Estimates.NestedTransferredShell

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

theorem mulC_const (k : ℝ) (p : CellL2) :
    cellMulC (ContinuousMap.const ℝ k) p=k • p := by
  apply Lp.ext
  filter_upwards [cell_mulC_ae (ContinuousMap.const ℝ k) p,Lp.coeFn_smul k p] with x h1 h2
  simp only [h1,h2,ContinuousMap.const_apply,Pi.smul_apply,smul_eq_mul]

noncomputable def nestedForwardForm (d : ℝ) (b db : C(ℝ,ℝ)) (k : ℝ)
    (p p2 q q1 q2 : CellL2) : ℝ :=
  -d⁻¹^4*inner ℝ p2 q2+inner ℝ p
    ((-d⁻¹^2) • q2+cellMulC (-b) q1+cellMulC (ContinuousMap.const ℝ k-db) q)

noncomputable def nestedReverseForm (d : ℝ) (b : C(ℝ,ℝ)) (k : ℝ)
    (Q Q2 f f1 f2 : CellL2) : ℝ :=
  -d⁻¹^4*inner ℝ Q2 f2+inner ℝ Q
    ((-d⁻¹^2) • f2+cellMulC b f1+k • f)

theorem nested_reverse_as_primal (d : ℝ) (b : C(ℝ,ℝ)) (k : ℝ)
    {p p1 p2 q q1 q2 : CellL2}
    (HP : CellZeroTraceJet p p1 p2) (HQ : CellZeroTraceJet q q1 q2) :
    nestedReverseForm d b k q q2 p p1 p2 =
      nestedPrimalPair d b k p p1 p2 q q1 q2 := by
  have H := two_zero_jets_second_pair HP HQ
  have H2 : inner ℝ q p2= -inner ℝ p1 q1 := H.2.symm.trans H.1
  simp only [nestedReverseForm,nestedPrimalPair,inner_add_right,inner_add_left,
    inner_smul_right,real_inner_smul_left]
  rw [H2,real_inner_comm p2 q2,real_inner_comm (cellMulC b p1) q,
    real_inner_comm p q]
  ring

theorem nested_forward_as_primal (d : ℝ) (b db : C(ℝ,ℝ)) (k : ℝ)
    (hb : ∀ x, HasDerivAt b (db x) x)
    {p p1 p2 q q1 q2 : CellL2}
    (HP : CellZeroTraceJet p p1 p2) (HQ : CellZeroTraceJet q q1 q2) :
    nestedForwardForm d b db k p p2 q q1 q2 =
      nestedPrimalPair d b k p p1 p2 q q1 q2 := by
  have H := two_zero_jets_same_window_pair HP HQ b db (ContinuousMap.const ℝ k) hb d
  rw [mulC_const] at H
  exact H.trans (nested_reverse_as_primal d b k HP HQ)

/-- Genuine two-wall weak forms, including the actual transfer curvatures.
Only the cutoff reverse restriction is required to be clamped, and its jet
is proved from the original mother jet rather than assumed. -/
theorem nested_genuine_weak_shell (lc dc lm dm : ℝ)
    (hc : 0<dc) (hm : 0<dm) (hsub : Ioc lc (lc+dc) ⊆ Ioc lm (lm+dm))
    (χ χ1 χ2 bc dbc bm : C(ℝ,ℝ)) (kc km : ℝ)
    (hχ : ∀ x, HasDerivAt χ (χ1 x) x) (hχ1 : ∀ x, HasDerivAt χ1 (χ2 x) x)
    (χz : ∀ x, x ∉ Ioo (0:ℝ) 1 → χ x=0)
    (χ1z : ∀ x, x ∉ Ioo (0:ℝ) 1 → χ1 x=0)
    (χ2z : ∀ x, x ∉ Ioo (0:ℝ) 1 → χ2 x=0)
    (hbc : ∀ x, HasDerivAt bc (dbc x) x)
    {p p1 p2 Q Q1 Q2 : CellL2}
    (HP : CellZeroTraceJet p p1 p2) (HQ : CellZeroTraceJet Q Q1 Q2) :
    let C := wallCoordinateTransfer lc dc lm dm
    let R := ContinuousLinearMap.adjoint C
    let q := R Q
    let q1 := (dc/dm) • R Q1
    let q2 := (dc/dm)^2 • R Q2
    let f := cellMulC χ p
    let f1 := cellMulC χ p1+cellMulC χ1 p
    let f2 := cellMulC χ p2+2 • cellMulC χ1 p1+cellMulC χ2 p
    let bmr := wallPullbackCoeff lc dc lm dm bm
    nestedForwardForm dc bc dbc kc p p2
      (cellMulC χ q) (cellMulC χ q1+cellMulC χ1 q)
      (cellMulC χ q2+2 • cellMulC χ1 q1+cellMulC χ2 q)
    -nestedReverseForm dm bm km Q Q2 (C f) ((dm/dc) • C f1) ((dm/dc)^2 • C f2)
    +inner ℝ (C ((km-kc) • f+cellMulC ((dm/dc) • bmr-bc) f1)) Q
    = -dc⁻¹^4*inner ℝ p2 (2 • cellMulC χ1 q1+cellMulC χ2 q)
      +dc⁻¹^4*inner ℝ (2 • cellMulC χ1 p1+cellMulC χ2 p) q2
      +dc⁻¹^2*(inner ℝ p1 (cellMulC χ1 q)-inner ℝ (cellMulC χ1 p) q1)
      -inner ℝ (cellMulC bc (cellMulC χ1 p)) q := by
  intro C R q q1 q2 f f1 f2 bmr
  have HF := wall_transfer_cutoff_jet lc dc lm dm hc hm hsub HP χ χ1 χ2 hχ hχ1
  have HF' : CellZeroTraceJet (C f) ((dm/dc) • C f1) ((dm/dc)^2 • C f2) := by
    simpa only [C,f,f1,f2,two_smul,two_nsmul] using HF
  have HR := wall_reverse_cutoff_zero_trace_jet lc dc lm dm hc hm hsub HQ χ χ1 χ2
    hχ hχ1 χz χ1z χ2z
  have HR' : CellZeroTraceJet (cellMulC χ q)
      (cellMulC χ q1+cellMulC χ1 q)
      (cellMulC χ q2+2 • cellMulC χ1 q1+cellMulC χ2 q) := by
    dsimp only [q,q1,q2,R,C]
    convert HR using 1 <;> simp only [map_smul] <;> module
  rw [nested_forward_as_primal dc bc dbc kc hbc HP HR',
    nested_reverse_as_primal dm bm km HF' HQ]
  exact nested_transferred_primal_shell lc dc lm dm hc hm hsub χ χ1 χ2 bc bm kc km p p1 p2 Q Q1 Q2

end KS.Stability
