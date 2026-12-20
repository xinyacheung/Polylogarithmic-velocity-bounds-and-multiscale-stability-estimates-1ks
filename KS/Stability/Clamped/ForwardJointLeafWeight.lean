import KS.Stability.JointWalls.WeightedTubeEndpoint
import KS.Stability.JointWalls.PhysicalEndpointMass
import KS.Stability.Clamped.ForwardPhysicalRawNorms
import KS.Stability.Clamped.ForwardAncestorAffineCollar
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Identifies the chart expression with the existing joint wall
generation input. The ancestor is the original common physical field. -/
theorem actual_forward_joint_leaf_raw_weight {n : ℕ} {φ : H1}
    {hφ : star (h1ToL2 φ)=h1ToL2 φ} {Mc Mm : ℝ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
    (P : JointWallLeaf φ hφ Mc Mm) (r : ℝ) (_hr : r∈Icc 0 P.duration.val) :
    let T := P.duration
    let θ : TimeInterval T := projIcc 0 T.val T.property r
    let B : C(ℝ,ℝ) := -ancestorPhysical (jointWallPhysicalAncestor j (P.start+r))
      (movingWall P.lc P.vc r) (movingWall P.dc P.ec r)
    let w := (affineWall T P.dc P.ec) θ
    let f := P.W.path θ
    let z := P.W.curvature r
    (∀ y,B y= -actualAncestorForwardPotential j P.start P.lc P.dc P.vc P.ec (r,y)) ∧
    ‖ancestorExp B f‖^2=
      roughCellPair (fun y => actualAncestorForwardWeight j P.start P.lc P.dc P.vc P.ec (r,y)) f f ∧
    P.weightedChild (jointWallPhysicalAncestor j) r=
      childJetNorm w (ancestorExp B f)
        (ancestorExp B (cellVolterra z)) (ancestorExp B z) := by
  intro T θ B w f z
  have Bval (y : ℝ) : B y= -actualAncestorForwardPotential j P.start P.lc P.dc P.vc P.ec (r,y) := by
    rfl
  refine ⟨Bval,?_,?_⟩
  · rw [actual_forward_exp_raw_mass]
    congr 1
  · rfl

/-- Return the true input and final values in the form consumed by the
joint generation, including the complete chronological graph integral. -/
theorem actual_forward_joint_leaf_closed_of_chart {n : ℕ} {φ : H1}
    {hφ : star (h1ToL2 φ)=h1ToL2 φ} {Mc Mm : ℝ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
    (P : JointWallLeaf φ hφ Mc Mm) (rate ℘ : ℝ) :
    let T := P.duration
    let B := fun r => -ancestorPhysical (jointWallPhysicalAncestor j (P.start+r))
       (movingWall P.lc P.vc r) (movingWall P.dc P.ec r)
    let θ := projIcc 0 T.val T.property
    let Q := fun r y => actualAncestorForwardWeight j P.start P.lc P.dc P.vc P.ec (r,y)
    let E := fun r => roughCellPair (Q r) (P.W.path (θ r)) (P.W.path (θ r))
    let X := P.weightedChild (jointWallPhysicalAncestor j)
    E T.val+(∫ r in 0..T.val,(X r)^2/℘)≤E 0*Real.exp (rate*T.val) →
    ‖ancestorExp (B T.val) (P.W.path (terminalTime T))‖^2+
      (∫ r,(X r)^2 ∂timeMeasure T)/℘≤
      ‖ancestorExp (B 0) P.f‖^2*Real.exp (rate*T.val) := by
  intro T B θ Q E X law
  have t₀ : θ 0=initialTime T := projIcc_of_mem T.property ⟨le_rfl,T.property⟩
  have t₁ : θ T.val=terminalTime T := projIcc_of_mem T.property ⟨T.property,le_rfl⟩
  have start := (actual_forward_joint_leaf_raw_weight j P 0 ⟨le_rfl,T.property⟩).2.1
  have finish := (actual_forward_joint_leaf_raw_weight j P T.val ⟨T.property,le_rfl⟩).2.1
  change ‖ancestorExp (B 0) (P.W.path (θ 0))‖^2=E 0 at start
  change ‖ancestorExp (B T.val) (P.W.path (θ T.val))‖^2=E T.val at finish
  have initial : P.W.path (initialTime T)=P.f := P.W.initial
  rw [t₀,initial] at start
  rw [t₁] at finish
  rw [start,finish]
  rw [intervalIntegral.integral_of_le T.property,integral_div] at law
  exact law

end KS.Stability
