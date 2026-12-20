import KS.Stability.Clamped.ReverseAncestorSpatial

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

noncomputable def ancestorPhysical (B : C(ℝ,ℝ)) (l d : ℝ) : C(ℝ,ℝ) :=
  ⟨fun y => B (l+d*y),B.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))⟩

/-- Physical B has exactly the reference derivatives d A and d² A'.
There is no half-density in a coefficient. -/
theorem ancestor_physical_derivatives (B A A' : C(ℝ,ℝ))
    (hB : ∀ x,HasDerivAt B (A x) x) (hA : ∀ x,HasDerivAt A (A' x) x) (l d : ℝ) :
    (∀ y,HasDerivAt (ancestorPhysical B l d) ((d • ancestorPhysical A l d) y) y) ∧
    (∀ y,HasDerivAt (d • ancestorPhysical A l d) ((d^2 • ancestorPhysical A' l d) y) y) := by
  have hl (y : ℝ) : HasDerivAt (fun z : ℝ => l+d*z) d y := by
    simpa only [mul_one,id_eq] using ((hasDerivAt_id y).const_mul d).const_add l
  constructor
  · intro y
    change HasDerivAt (fun z => B (l+d*z)) (d*A (l+d*y)) y
    have H := (hB (l+d*y)).comp y (hl y)
    simpa only [Function.comp_def,mul_comm] using H
  · intro y
    change HasDerivAt (fun z => d*A (l+d*z)) (d^2*A' (l+d*y)) y
    have H := ((hA (l+d*y)).comp y (hl y)).const_mul d
    change HasDerivAt (fun z => d*A (l+d*z)) (d*(A' (l+d*y)*d)) y at H
    convert H using 1; ring
/-- The two charts evaluate ONE physical B at the same point. -/
theorem ancestor_physical_pullback (B : C(ℝ,ℝ)) (lc dc lm dm : ℝ) (hm : dm≠0) :
    wallPullbackCoeff lc dc lm dm (ancestorPhysical B lm dm)=ancestorPhysical B lc dc := by
  ext z
  change B (lm+dm*((lc+dc*z-lm)/dm))=B (lc+dc*z)
  congr 1
  field_simp [hm]
  ring

/-- Full actual L² mother-to-child transfer commutes with the common weight.
The square-root width ratio is already inside the SAME adjoint transfer. -/
theorem ancestor_physical_transfer (B : C(ℝ,ℝ)) (lc dc lm dm : ℝ)
    (hc : 0<dc) (hm : 0<dm) (hsub : Ioc lc (lc+dc) ⊆ Ioc lm (lm+dm)) (Q : CellL2) :
    let R := ContinuousLinearMap.adjoint (wallCoordinateTransfer lc dc lm dm)
    R (ancestorExp (ancestorPhysical B lm dm) Q)=
      ancestorExp (ancestorPhysical B lc dc) (R Q) := by
  intro R
  have H := nested_pullback_multiplier lc dc lm dm hc hm hsub
    (ancestorExpC (ancestorPhysical B lm dm)) Q
  have he : wallPullbackCoeff lc dc lm dm (ancestorExpC (ancestorPhysical B lm dm))=
      ancestorExpC (ancestorPhysical B lc dc) := by
    ext z
    change Real.exp (B (lm+dm*((lc+dc*z-lm)/dm)))=Real.exp (B (lc+dc*z))
    congr 2
    field_simp [hm.ne']
    ring
  rw [he] at H
  exact H

/-- Exact change of the five ACTUAL slots; B needs only continuity for this
identity. Weak spatial derivatives are used only to identify covariant slots. -/
theorem ancestor_shell_actual_rewrite (B : C(ℝ,ℝ)) (d : ℝ)
    (χ1 χ2 b : C(ℝ,ℝ)) (p p1 p2 q q1 q2 : CellL2) :
    ancestorShell d χ1 χ2 b p p1 p2 q q1 q2=
    ancestorShell d χ1 χ2 b
      (ancestorExp (-B) p) (ancestorExp (-B) p1) (ancestorExp (-B) p2)
      (ancestorExp B q) (ancestorExp B q1) (ancestorExp B q2) := by
  have hi (z : CellL2) : ancestorExp (-B) (ancestorExp B z)=z := by
    simpa only [neg_neg] using ancestor_exp_inverse (-B) z
  have H := ancestor_common_shell_cancel B d χ1 χ2 b
    (ancestorExp (-B) p) (ancestorExp (-B) p1) (ancestorExp (-B) p2)
    (ancestorExp B q) (ancestorExp B q1) (ancestorExp B q2)
  simpa only [ancestor_exp_inverse,hi] using H

/-- The original physical weak form difference INCLUDING the true wall-time
term. It is defined before any common-ancestor conjugation. -/
noncomputable def actualAncestorShellDifference (U DU : C(ℝ,ℝ))
    (lc dc lm dm vc ec vm em : ℝ) (χ χ1 χ2 : C(ℝ,ℝ))
    (p p1 p2 Q Q1 Q2 : CellL2) : ℝ :=
  let C := wallCoordinateTransfer lc dc lm dm
  let R := ContinuousLinearMap.adjoint C
  let q := R Q
  let q1 := (dc/dm) • R Q1
  let q2 := (dc/dm)^2 • R Q2
  let f := cellMulC χ p
  let f1 := cellMulC χ p1+cellMulC χ1 p
  let f2 := cellMulC χ p2+2 • cellMulC χ1 p1+cellMulC χ2 p
  nestedForwardForm dc (physicalWallDrift U lc dc vc ec)
    (physicalWallDriftD DU lc dc ec) (ec/(2*dc)) p p2
    (cellMulC χ q) (cellMulC χ q1+cellMulC χ1 q)
    (cellMulC χ q2+2 • cellMulC χ1 q1+cellMulC χ2 q)
  -nestedReverseForm dm (physicalWallDrift U lm dm vm em) (em/(2*dm))
    Q Q2 (C f) ((dm/dc) • C f1) ((dm/dc)^2 • C f2)
  +inner ℝ (C ((em/(2*dm)-ec/(2*dc)) • f+
      cellMulC (relativeWallVelocity lc dc lm dm vc ec vm em) f1)) Q

/-- The genuine source-19 mother/child commutator in a NONZERO common B.
The mother derivative scales are dc/dm and (dc/dm)², and no child-wall
zero trace is assumed for the uncut mother restriction. -/
theorem nested_actual_ancestor_shell (U DU B : C(ℝ,ℝ))
    (hU : ∀ x,HasDerivAt U (DU x) x)
    (lc dc lm dm vc ec vm em : ℝ) (hc : 0<dc) (hm : 0<dm)
    (hsub : Ioc lc (lc+dc) ⊆ Ioc lm (lm+dm))
    (χ χ1 χ2 : C(ℝ,ℝ))
    (hχ : ∀ x,HasDerivAt χ (χ1 x) x) (hχ1 : ∀ x,HasDerivAt χ1 (χ2 x) x)
    (χz : ∀ x,x ∉ Ioo (0:ℝ) 1 → χ x=0)
    (χ1z : ∀ x,x ∉ Ioo (0:ℝ) 1 → χ1 x=0)
    (χ2z : ∀ x,x ∉ Ioo (0:ℝ) 1 → χ2 x=0)
    {p p1 p2 Q Q1 Q2 : CellL2}
    (HP : CellZeroTraceJet p p1 p2) (HQ : CellZeroTraceJet Q Q1 Q2) :
    let R := ContinuousLinearMap.adjoint (wallCoordinateTransfer lc dc lm dm)
    let Bc := ancestorPhysical B lc dc
    actualAncestorShellDifference U DU lc dc lm dm vc ec vm em χ χ1 χ2 p p1 p2 Q Q1 Q2=
    ancestorShell dc χ1 χ2 (physicalWallDrift U lc dc vc ec)
      (ancestorExp (-Bc) p) (ancestorExp (-Bc) p1) (ancestorExp (-Bc) p2)
      (ancestorExp Bc (R Q)) (ancestorExp Bc ((dc/dm) • R Q1))
      (ancestorExp Bc ((dc/dm)^2 • R Q2)) := by
  intro R Bc
  have H := nested_actual_wall_shell U DU hU lc dc lm dm vc ec vm em hc hm hsub
    χ χ1 χ2 hχ hχ1 χz χ1z χ2z HP HQ
  dsimp only at H
  rw [← nested_material_shell_integral U lc dc vc ec χ1 p (R Q)] at H
  have H' : actualAncestorShellDifference U DU lc dc lm dm vc ec vm em χ χ1 χ2 p p1 p2 Q Q1 Q2=
      ancestorShell dc χ1 χ2 (physicalWallDrift U lc dc vc ec)
        p p1 p2 (R Q) ((dc/dm) • R Q1) ((dc/dm)^2 • R Q2) := by
    simpa only [actualAncestorShellDifference,ancestorShell,two_smul,sub_eq_add_neg] using H
  exact H'.trans (ancestor_shell_actual_rewrite Bc dc χ1 χ2
    (physicalWallDrift U lc dc vc ec) p p1 p2 (R Q) ((dc/dm) • R Q1) ((dc/dm)^2 • R Q2))

end KS.Stability




