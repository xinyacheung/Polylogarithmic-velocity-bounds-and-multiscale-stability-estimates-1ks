import KS.Stability.Flanks.WeightedSuffix
import KS.Stability.JointWalls.WeightedEndpoints
import KS.Stability.JointWalls.PhysicalEndpointMass
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Identify the two true rough energy traces with the initial norm and
the norm of the actual adjoint canonical propagator on its terminal datum. -/
theorem macro_flank_canonical_endpoints {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {T : ℝ≥0} {s M : ℝ} {n : ℕ} (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
    (U : CanonicalWallCell φ hφ s T M) (g : CellL2) (R : ℝ) (rp : 0<R) (K : ℝ) :
    let Anc:=jointWallPhysicalAncestor j
    let Ba:=ancestorPhysical (Anc s) U.l U.d
    let Bb:=ancestorPhysical (Anc (s+T.val)) (U.l+U.v*T.val) (U.d+U.e*T.val)
    let W:=U.V (ancestorExp (-Bb) g)
    let θ:=projIcc 0 T.val T.property
    let q:=actualAncestorReverseWeight j s T.val U.l U.d U.v U.e
    let X:=ancestorReverseChart s T.val U.l U.d U.v U.e
    let w:=physicalTwoFlankWeight φ hφ R rp K (31/25) (5/4)
    let E:=fun r=>roughCellPair (fun y=>q (r,y)/w (X (r,y)).1 (X (r,y)).2) (W.agePath (θ r)) (W.agePath (θ r))
    E 0=macroFlankMass φ hφ R rp K (s+T.val) (U.l+U.v*T.val) (U.d+U.e*T.val) g ∧
      E T.val=macroFlankMass φ hφ R rp K s U.l U.d (ContinuousLinearMap.adjoint (jointWallConjugatedFlow Ba Bb U.S) g) := by
  intro Anc Ba Bb W θ q X w E
  have B (r : ℝ) (y : ℝ) : q (r,y)=Real.exp (2*ancestorPhysical (Anc (s+T.val-r))
      (U.l+U.v*(T.val-r)) (U.d+U.e*(T.val-r)) y) := rfl
  have mass (r : ℝ) (p : CellL2) :
      roughCellPair (fun y=>q (r,y)/w (X (r,y)).1 (X (r,y)).2) p p=
      macroFlankMass φ hφ R rp K (s+T.val-r) (U.l+U.v*(T.val-r)) (U.d+U.e*(T.val-r))
        (ancestorExp (ancestorPhysical (Anc (s+T.val-r)) (U.l+U.v*(T.val-r)) (U.d+U.e*(T.val-r))) p) := by
    let C:=ancestorPhysical (Anc (s+T.val-r)) (U.l+U.v*(T.val-r)) (U.d+U.e*(T.val-r))
    apply integral_congr_ae (μ:=cellMeasure)
    filter_upwards [cell_mulC_ae (ancestorExpC C) p] with y eqn
    change (ancestorExp C p) y=Real.exp (C y)*p y at eqn
    change q (r,y)/w (X (r,y)).1 (X (r,y)).2*(p y*p y)=((ancestorExp C p) y)^2/w (X (r,y)).1 (X (r,y)).2
    rw [eqn,B,two_mul,Real.exp_add]
    dsimp only [C];ring
  have z0 : θ 0=initialTime T := projIcc_of_mem T.property ⟨le_rfl,T.property⟩
  have zT : θ T.val=terminalTime T := projIcc_of_mem T.property ⟨T.property,le_rfl⟩
  have back : W.agePath (terminalTime T)=ContinuousLinearMap.adjoint U.S (ancestorExp (-Bb) g) := by
    have H:=U.reverse (ancestorExp (-Bb) g)
    change W.agePath (timeReverse T (initialTime T))=_ at H
    have re : timeReverse T (initialTime T)=terminalTime T := Subtype.ext (sub_zero _)
    rwa [re] at H
  have adj : ancestorExp Ba (ContinuousLinearMap.adjoint U.S (ancestorExp (-Bb) g))=
      ContinuousLinearMap.adjoint (jointWallConjugatedFlow Ba Bb U.S) g := by
    apply ext_inner_left ℝ
    intro x
    calc
      _ = inner ℝ (ancestorExp Ba x) (ContinuousLinearMap.adjoint U.S (ancestorExp (-Bb) g)) := (joint_wall_ancestor_symmetric _ _ _).symm
      _ = inner ℝ (U.S (ancestorExp Ba x)) (ancestorExp (-Bb) g) := ContinuousLinearMap.adjoint_inner_right _ _ _
      _ = inner ℝ (jointWallConjugatedFlow Ba Bb U.S x) g := (joint_wall_conjugated_pair _ _ _ _ _).symm
      _ = _ := (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
  constructor
  · have H:=mass 0 (W.agePath (θ 0))
    have init : W.agePath (initialTime T)=ancestorExp (-Bb) g:=W.terminal
    simpa only [E,sub_zero,z0,init,show ancestorPhysical (Anc (s+T.val)) (U.l+U.v*T.val) (U.d+U.e*T.val)=Bb from rfl,
      ancestor_exp_inverse] using H
  · have H:=mass T.val (W.agePath (θ T.val))
    simpa only [E,sub_self,add_sub_cancel_right,mul_zero,add_zero,zT,back,
      show ancestorPhysical (Anc s) U.l U.d=Ba from rfl,adj] using H

end KS.Stability
