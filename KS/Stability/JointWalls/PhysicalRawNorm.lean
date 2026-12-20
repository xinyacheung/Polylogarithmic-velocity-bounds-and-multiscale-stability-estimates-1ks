import KS.Stability.JointWalls.PhysicalEndpointMass
import KS.Stability.JointWalls.ChronologicalReturn
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
noncomputable def jointWallReceiverMass (B : C(ℝ,ℝ)) (l d t o₁ o₂ u κ : ℝ)
    (p : CellL2) : ℝ :=
  let b := ancestorPhysical B l d
  let L := normalizedAffineTilt (κ*d) (-(κ*(l-(o₁+u*t))))
  let R := normalizedAffineTilt (-(κ*d)) (-(-κ*(l-(o₂+u*t))))
  roughCellPair (fun y => Real.exp (2*(b y+L y))) p p+
    roughCellPair (fun y => Real.exp (2*(b y+R y))) p p

theorem joint_wall_receiver_mass_eq (B : C(ℝ,ℝ)) (L D : ℝ → ℝ) (t o₁ o₂ u κ : ℝ) (p : CellL2) :
    jointWallReceiverMass B (L t) (D t) t o₁ o₂ u κ p=
      motherEndpointEnergy L (fun t => L t+D t) o₁ o₂ u κ t (ancestorExp (ancestorPhysical B (L t) (D t)) p) := by
  have H := joint_wall_physical_endpoint_mass B L (fun t => L t+D t) t o₁ u κ p
  have K := joint_wall_physical_endpoint_mass B L (fun t => L t+D t) t o₂ u (-κ) p
  dsimp only at H K
  simp only [add_sub_cancel_left,neg_mul] at H K
  unfold jointWallReceiverMass motherEndpointEnergy
  simp only [neg_mul]
  exact congrArg₂ (·+·) H K

noncomputable def jointWallRawMother (B : C(ℝ,ℝ)) (l d t o₁ o₂ u κ k : ℝ)
    (p dp z : CellL2) : ℝ :=
  let b := ancestorPhysical B l d
  let L := normalizedAffineTilt (κ*d) (-(κ*(l-(o₁+u*t))))
  let R := normalizedAffineTilt (-(κ*d)) (-(-κ*(l-(o₂+u*t))))
  (motherJetNorm L R d k (ancestorExp b p) (ancestorExp b dp) (ancestorExp b z))^2

/-- Move a genuine two-sign age estimate to the physical clock, with the
same L² paths and the same ancestor evaluated at the true left/right times. -/
theorem joint_wall_physical_raw_norm {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {g : CellL2}
    (W : ReverseClampedEvolution φ hφ s l d v e M g)
    (B : ℝ → C(ℝ,ℝ)) (o₁ o₂ u κ k rate : ℝ) :
    let θ := projIcc 0 T.val T.property
    let H := fun (t : TimeInterval T) => jointWallRawMother (B (s+t.val)) (l t) (d t) (s+t.val) o₁ o₂ u κ k
    let E := fun (t : TimeInterval T) => jointWallReceiverMass (B (s+t.val)) (l t) (d t) (s+t.val) o₁ o₂ u κ
    let age := fun r => H (timeReverse T (θ r)) (W.agePath (θ r)) (cellVolterra (W.ageCurvature r)) (W.ageCurvature r)
    let Z := timeReflection T.val (timeExtend W.ageCurvature)
    let phy := fun r => H (θ r) (W.physicalPath (θ r)) (cellVolterra (Z r)) (Z r)
    let e := fun r => E (timeReverse T (θ r)) (W.agePath (θ r))
    IntervalIntegrable age volume 0 T.val → e T.val+(∫ r in 0..T.val,age r)/96≤e 0*Real.exp rate →
    Integrable phy (timeMeasure T) ∧
      E (initialTime T) (W.physicalPath (initialTime T))+(∫ r,phy r ∂timeMeasure T)/96≤
      E (terminalTime T) g*Real.exp rate := by
  intro θ H E age Z phy e int ageBound
  obtain ⟨iph,ip⟩ := joint_wall_chronological_return W H int
  refine ⟨iph,?_⟩
  rw [ip]
  have atT : θ T.val=terminalTime T := projIcc_of_mem T.property ⟨T.property,le_rfl⟩
  have at0 : θ 0=initialTime T := projIcc_of_mem T.property ⟨le_rfl,T.property⟩
  have rev0 : timeReverse T (initialTime T)=terminalTime T := Subtype.ext (sub_zero _)
  have revT : timeReverse T (terminalTime T)=initialTime T := Subtype.ext (sub_self _)
  dsimp only [e] at ageBound
  have init : W.agePath (initialTime T)=g := W.terminal
  rw [atT,at0,revT,rev0,init] at ageBound
  unfold ReverseClampedEvolution.physicalPath
  rw [rev0]
  exact ageBound
end KS.Stability