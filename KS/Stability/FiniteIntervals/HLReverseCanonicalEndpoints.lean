import KS.Stability.JointWalls.WeightedEndpoints
import KS.Stability.JointWalls.PhysicalEndpointMass
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Identify the two true rough energy traces with the initial norm and
the norm of the actual adjoint canonical propagator on its terminal datum. -/
theorem finite_HL_reverse_canonical_endpoints {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {T : ℝ≥0} {s M : ℝ} {n : ℕ} (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
    (U : CanonicalWallCell φ hφ s T M) (g : CellL2) :
    let Anc:=jointWallPhysicalAncestor j
    let Ba:=ancestorPhysical (Anc s) U.l U.d
    let Bb:=ancestorPhysical (Anc (s+T.val)) (U.l+U.v*T.val) (U.d+U.e*T.val)
    let W:=U.V (ancestorExp (-Bb) g)
    let θ:=projIcc 0 T.val T.property
    let q:=actualAncestorReverseWeight j s T.val U.l U.d U.v U.e
    let E:=fun r=>roughCellPair (fun y=>q (r,y)) (W.agePath (θ r)) (W.agePath (θ r))
    E 0=‖g‖^2 ∧ E T.val=‖ContinuousLinearMap.adjoint (jointWallConjugatedFlow Ba Bb U.S) g‖^2 := by
  intro Anc Ba Bb W θ q E
  have B (r : ℝ) (y : ℝ) : q (r,y)=Real.exp (2*ancestorPhysical (Anc (s+T.val-r))
      (U.l+U.v*(T.val-r)) (U.d+U.e*(T.val-r)) y) := rfl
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
  · have H:=joint_wall_weighted_cell_mass Bb (fun y=>q (0,y))
      (fun y _=>by simpa only [sub_zero] using B 0 y) (W.agePath (θ 0))
    have init : W.agePath (initialTime T)=ancestorExp (-Bb) g := W.terminal
    rw [z0,init] at H
    rw [show ancestorExp Bb (ancestorExp (-Bb) g)=g from ancestor_exp_inverse Bb g] at H
    simpa only [E,z0,init] using H.symm
  · have H:=joint_wall_weighted_cell_mass Ba (fun y=>q (T.val,y))
      (fun y _=>by simpa only [sub_self,add_sub_cancel_right,mul_zero,add_zero] using B T.val y) (W.agePath (θ T.val))
    rw [zT,back,adj] at H
    simpa only [E,zT,back] using H.symm
end KS.Stability
