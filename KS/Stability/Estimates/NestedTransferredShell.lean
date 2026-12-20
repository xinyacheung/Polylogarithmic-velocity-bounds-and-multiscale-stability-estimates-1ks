import KS.Stability.Estimates.NestedPhysicalShell

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

/-- The complete mother form, with its actual first/second transferred
derivatives, written on the child reference interval. -/
theorem nested_mother_primal_pullback (lc dc lm dm : ℝ)
    (hc : 0<dc) (hm : 0<dm) (hsub : Ioc lc (lc+dc) ⊆ Ioc lm (lm+dm))
    (bm : C(ℝ,ℝ)) (km : ℝ) (f f1 f2 Q Q1 Q2 : CellL2) :
    let C := wallCoordinateTransfer lc dc lm dm
    let R := ContinuousLinearMap.adjoint C
    nestedPrimalPair dm bm km (C f) ((dm/dc) • C f1) ((dm/dc)^2 • C f2) Q Q1 Q2 =
      -dc⁻¹^4*inner ℝ f2 ((dc/dm)^2 • R Q2)+
      dc⁻¹^2*inner ℝ f1 ((dc/dm) • R Q1)+
      inner ℝ ((dm/dc) • cellMulC (wallPullbackCoeff lc dc lm dm bm) f1+km • f) (R Q) := by
  intro C R
  have H4 := nested_fourth_pair_scale lc dc lm dm hc.ne' hm.ne' f2 Q2
  have H2 := nested_second_pair_scale lc dc lm dm hc.ne' hm.ne' f1 Q1
  have Hb : inner ℝ (cellMulC bm (C f1)) Q =
      inner ℝ (cellMulC (wallPullbackCoeff lc dc lm dm bm) f1) (R Q) := by
    rw [mulC_pair_swap]
    change inner ℝ (wallCoordinateTransfer lc dc lm dm f1) (cellMulC bm Q)=_
    rw [nested_pullback_inner,nested_pullback_multiplier lc dc lm dm hc hm hsub,
      ← mulC_pair_swap]
  change _ = _ at H4 H2
  dsimp only [nestedPrimalPair]
  rw [real_inner_comm Q2 ((dm/dc)^2 • C f2),
    real_inner_comm Q1 ((dm/dc) • C f1)]
  simp only [map_smul,inner_add_left,real_inner_smul_left]
  rw [Hb]
  have H0 : inner ℝ (C f) Q=inner ℝ f (R Q) := nested_pullback_inner lc dc lm dm f Q
  rw [H0]
  linarith

/-- Exact shell identity using the ORIGINAL child-to-mother transfer and
its Hilbert adjoint. The relative-wall tangent is still present in full. -/
theorem nested_transferred_primal_shell (lc dc lm dm : ℝ)
    (hc : 0<dc) (hm : 0<dm) (hsub : Ioc lc (lc+dc) ⊆ Ioc lm (lm+dm))
    (χ χ1 χ2 bc bm : C(ℝ,ℝ)) (kc km : ℝ)
    (p p1 p2 Q Q1 Q2 : CellL2) :
    let C := wallCoordinateTransfer lc dc lm dm
    let R := ContinuousLinearMap.adjoint C
    let q := R Q
    let q1 := (dc/dm) • R Q1
    let q2 := (dc/dm)^2 • R Q2
    let f := cellMulC χ p
    let f1 := cellMulC χ p1+cellMulC χ1 p
    let f2 := cellMulC χ p2+2 • cellMulC χ1 p1+cellMulC χ2 p
    let bmr := wallPullbackCoeff lc dc lm dm bm
    nestedPrimalPair dc bc kc p p1 p2
      (cellMulC χ q) (cellMulC χ q1+cellMulC χ1 q)
      (cellMulC χ q2+2 • cellMulC χ1 q1+cellMulC χ2 q)
    -nestedPrimalPair dm bm km (C f) ((dm/dc) • C f1) ((dm/dc)^2 • C f2) Q Q1 Q2
    +inner ℝ (C ((km-kc) • f+cellMulC ((dm/dc) • bmr-bc) f1)) Q
    = -dc⁻¹^4*inner ℝ p2 (2 • cellMulC χ1 q1+cellMulC χ2 q)
      +dc⁻¹^4*inner ℝ (2 • cellMulC χ1 p1+cellMulC χ2 p) q2
      +dc⁻¹^2*(inner ℝ p1 (cellMulC χ1 q)-inner ℝ (cellMulC χ1 p) q1)
      -inner ℝ (cellMulC bc (cellMulC χ1 p)) q := by
  intro C R q q1 q2 f f1 f2 bmr
  rw [nested_mother_primal_pullback lc dc lm dm hc hm hsub,
    nested_pullback_inner]
  exact nested_common_child_shell dc (dm/dc) kc km χ χ1 χ2 bc bmr p p1 p2 q q1 q2

end KS.Stability
