import KS.Stability.JointWalls.StoppedPhysicalReserve
open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
noncomputable def jointWallDriftTilt (l d t o u γ : ℝ) : C(ℝ,ℝ) :=
  ⟨fun y => γ*(l+d*y-(o+u*t)),by fun_prop⟩
namespace JointWallLeaf
set_option maxHeartbeats 1500000 in
theorem weighted_stopped_single_trace {α g κ : ℝ} (hα : 0<α) (hg : 0<g ∧ g<1)
    (hκ₀ : 0≤κ) (hκ : 2*κ<α) (hE : 0<4/3-α-2*κ) :
    ∃ C m : ℝ,1≤C ∧ 1<m ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {Mc Mm : ℝ} (V₀ : ℝ) (n : ℕ)
    (P : JointWallLeaf φ hφ Mc Mm) (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ)
    (cert : ∀ i,ObservedAncestorProtection (j i)) (o obs tilt E₀ k : ℝ),
    let T := P.duration
    let V := scaleAmplitude V₀ g n
    let B := jointWallPhysicalAncestor j
    let E := fun r => ancestorExp ((ancestorPhysical (B (P.start+r)) (P.lm+P.vm*r) (P.dm+P.em*r))+
      jointWallDriftTilt (P.lm+P.vm*r) (P.dm+P.em*r) (P.start+r) o obs tilt)
    0<P.start → (∀ t : TimeInterval T,0<affineWall T P.dm P.em t) →
    1≤V₀ → m≤V → (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+α))) →
    (∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val) → (∀ i,1≤(j i).age) →
    1≤k → k^3=2*V → |tilt|≤k → 0≤E₀ →
    JointWallStoppedProtection j cert P.start T.val P.lm P.dm P.vm P.em obs V k E₀ →
    ‖E 0 (P.V.physicalPath (initialTime T))‖^2≤‖E T.val P.g‖^2*Real.exp (2*(C+E₀)*k^4*T.val) := by
  obtain ⟨C,m,hC,hm,physical⟩ := joint_wall_reverse_raw_graph hα hg hκ₀ hκ hE
  refine ⟨C,m,hC,hm,?_⟩
  intro φ hφ Mc Mm V₀ n P j cert o obs tilt E₀ k T V B E hs hd h0 hV wθ cap ages hk amp βcap epos protect
  obtain ⟨collars,domain,background⟩ := protect
  obtain ⟨b,c,hbc⟩ := reverse_lower_coefficients φ hφ P.start hs (affineWall T P.lm P.vm) (affineWall T P.dm P.em) hd P.vm P.em
  have H := physical V₀ n P.V hs hd b c hbc j cert P.lm P.dm o obs tilt (fun _ => rfl) (fun _ => rfl)
    E₀ k h0 hV wθ cap ages hk amp βcap epos collars domain background T.val ⟨T.property,le_rfl⟩
  let θ := projIcc 0 T.val T.property
  let q := fun r y => Real.exp (2*jointAncestorDaviesPotential j P.start T.val P.lm P.dm P.vm P.em o obs tilt ((θ r).val,y))
  let p := fun r => P.V.agePath (θ r)
  let en := fun r => roughCellPair (q r) (p r) (p r)
  let w := fun r => affineWall T P.dm P.em (timeReverse T (θ r))
  let D := fun r => (k^4*en r+(w r)⁻¹^2*roughCellPair (q r) (cellVolterra (P.V.ageCurvature r)) (cellVolterra (P.V.ageCurvature r))+
        (w r)⁻¹^4*roughCellPair (q r) (P.V.ageCurvature r) (P.V.ageCurvature r))/16
  have pos := (joint_wall_graph_time_data P.V hs hd j P.lm P.dm o obs tilt k).2.2.2
  have i0 : 0≤∫ r in 0..T.val,D r := intervalIntegral.integral_nonneg T.property (fun r _ => pos r)
  change en T.val+(∫ r in 0..T.val,D r)≤en 0*Real.exp (2*(C+E₀)*k^4*T.val) at H
  have Z := (le_add_of_nonneg_right i0).trans H
  have c0 : θ 0=initialTime T := projIcc_of_mem T.property ⟨le_rfl,T.property⟩
  have cT : θ T.val=terminalTime T := projIcc_of_mem T.property ⟨T.property,le_rfl⟩
  have rt : timeReverse T (initialTime T)=terminalTime T := Subtype.ext (sub_zero _)
  have init : P.V.agePath (initialTime T)=P.g := P.V.terminal
  have endeq (r : ℝ) (hr : r∈Icc 0 T.val) :
      ‖E (T.val-r) (p r)‖^2=en r := by
    apply joint_wall_weighted_cell_mass
    intro y _
    have c := congrArg Subtype.val (projIcc_of_mem T.property hr)
    change (θ r).val=r at c
    dsimp only [q,jointAncestorDaviesPotential,actualAncestorReversePotential,ancestorReverseChart,ContinuousMap.add_apply]
    rw [c,show P.start+T.val-r=P.start+(T.val-r) by ring]
    rfl
  have left := endeq T.val ⟨T.property,le_rfl⟩
  have right := endeq 0 ⟨le_rfl,T.property⟩
  dsimp only [p] at left right
  rw [cT,sub_self] at left
  rw [c0,sub_zero,init] at right
  change ‖E 0 (P.V.agePath (timeReverse T (initialTime T)))‖^2≤_
  rw [rt,left,right]
  exact Z
end JointWallLeaf
end KS.Stability