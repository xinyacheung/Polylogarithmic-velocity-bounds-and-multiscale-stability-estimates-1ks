import KS.Stability.JointWalls.TubeEstimate
import KS.Stability.JointWalls.WeightedObservationIntegral
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
namespace JointWallLeaf
variable {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {Mc Mm : ℝ} (P : JointWallLeaf φ hφ Mc Mm)
noncomputable def weightedChild (Anc : ℝ → C(ℝ,ℝ)) (r : ℝ) : ℝ :=
  let T := P.duration
  let θ := projIcc 0 T.val T.property
  let dc := movingWall P.dc P.ec
  let b := ancestorPhysical (Anc (P.start+r)) (movingWall P.lc P.vc r) (dc r)
  childJetNorm (dc (θ r).val) (ancestorExp (-b) (P.W.path (θ r)))
    (ancestorExp (-b) (cellVolterra (P.W.curvature r))) (ancestorExp (-b) (P.W.curvature r))

noncomputable def weightedMother (Anc : ℝ → C(ℝ,ℝ)) (o₁ o₂ u κ k r : ℝ) : ℝ :=
  let T := P.duration
  let lm := movingWall P.lm P.vm
  let _lc := movingWall P.lc P.vc
  let dm := movingWall P.dm P.em
  let _dc := movingWall P.dc P.ec
  let A₁ := κ*(P.lm-(o₁+u*P.start)+(P.vm-u)*T.val)
  let A₂ := -κ*(P.lm-(o₂+u*P.start)+(P.vm-u)*T.val)
  let B := -κ*(P.vm-u)
  let C := κ*(P.dm+P.em*T.val)
  let D := -κ*P.em
  let age := fun r => (timeReverse T (projIcc 0 T.val T.property r)).val
  let L := fun r => normalizedAffineTilt (C+D*age r) (-(A₁+B*age r))
  let R := fun r => normalizedAffineTilt (-(C+D*age r)) (-(A₂-B*age r))

  let θ := projIcc 0 T.val T.property
  let b := ancestorPhysical (Anc (P.start+r)) (lm r) (dm r)
  let Z := timeReflection T.val (timeExtend P.V.ageCurvature)
  motherJetNorm (L r) (R r) (dm (θ r).val) k (ancestorExp b (P.V.physicalPath (θ r)))
    (ancestorExp b (cellVolterra (Z r))) (ancestorExp b (Z r))

set_option maxHeartbeats 900000 in
theorem weighted_tube_endpoint (Anc : ℝ → C(ℝ,ℝ)) (lc' dc' lm' dm' : ℝ → ℝ) (ψ : Fin 4 → C(ℝ,ℝ)) (o u w o₁ o₂ κ k K1 K2 δ : ℝ)
    (geom : P.TubeGeometry lc' dc' lm' dm' ψ o u w o₁ o₂ κ k K1 K2 δ)
    (hX : MemLp (P.weightedChild Anc) 2 (timeMeasure P.duration))
    (hY : MemLp (P.weightedMother Anc o₁ o₂ u κ k) 2 (timeMeasure P.duration)) :
    let T := P.duration
    let pair := jointTubePair lc' dc' lm' dm' (ψ 0) o u w
    |pair (P.start+T.val) (P.W.path (terminalTime T)) P.g-pair P.start P.f (P.V.physicalPath (initialTime T))|≤
      (((6+k)*K1+2*K2)*Real.exp (-δ))*(Real.sqrt (∫ r,(P.weightedChild Anc r)^2 ∂timeMeasure T)*
        Real.sqrt (∫ r,(P.weightedMother Anc o₁ o₂ u κ k r)^2 ∂timeMeasure T)) := by
  intro T pair
  let lm := movingWall P.lm P.vm
  let lc := movingWall P.lc P.vc
  let dm := movingWall P.dm P.em
  let dc := movingWall P.dc P.ec
  let base := o+u*P.start
  let j := tubeCutJetFamily ψ P.lc P.dc P.vc P.ec base u w
  let dj := tubeCutTimeJetFamily ψ P.lc P.dc P.vc P.ec base u w
  let A₁ := κ*(P.lm-(o₁+u*P.start)+(P.vm-u)*T.val)
  let A₂ := -κ*(P.lm-(o₂+u*P.start)+(P.vm-u)*T.val)
  let B := -κ*(P.vm-u)
  let C := κ*(P.dm+P.em*T.val)
  let D := -κ*P.em
  let age := fun r => (timeReverse T (projIcc 0 T.val T.property r)).val
  let L := fun r => normalizedAffineTilt (C+D*age r) (-(A₁+B*age r))
  let R := fun r => normalizedAffineTilt (-(C+D*age r)) (-(A₂-B*age r))

  obtain ⟨hs,hp,hn,charts,hψ,hz,hw,left,right,hk,h1,h2,hx,hy,hsep,hU⟩ := geom
  have wall (l v t : ℝ) : HasDerivAt (movingWall l v) v t := by
    simpa [movingWall] using ((hasDerivAt_id t).const_mul v).const_add l
  obtain ⟨iS,HE⟩ := actual_physical_tube_moving_shell (T := T) lm lc dm dc P.vm P.vc P.em P.ec Mc Mm P.f P.g
    P.W P.V hs hp hn (fun t _ => ⟨wall ..,wall ..,wall ..,wall ..⟩) 0 T.val le_rfl T.property le_rfl ψ hψ hz
    P.lc P.dc base u w hw (fun _ _ => ⟨rfl,rfl⟩) left right
  have hqt (r : ℝ) (hr : r∈Icc 0 T.val) (z : ℝ) : dj r 0 z=(P.vc+P.ec*z-u)/(dc r)*j r 1 z := by
    change ((P.vc+P.ec*z-u)/w)*ψ 1 _=(P.vc+P.ec*z-u)/(dc r)*((dc r/w)*ψ 1 _)
    have dn : dc r≠0 := (hp r hr).2.ne'
    field_simp [hw.ne',dn]
  have cost := joint_wall_weighted_observation_integral (T:=T) lm lc dm dc P.vm P.vc P.em P.ec Mc Mm P.f P.g P.W P.V hs hp hn
    Anc (fun r => j r 1) (fun r => j r 2) (fun r => dj r 0) L R u k K1 K2 δ hk h1 h2 hx hy hsep hqt hU
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le T.property).mp iS) hX hY
  let F := fixedNestedFamily (T := T) lm lc dm dc hp hn
  have ep (t : TimeInterval T) (f g : CellL2) :
      inner ℝ (F.forward t (cellMulC (j t.val 0) f)) g=pair (P.start+t.val) f g := by
    obtain ⟨hl,hd,hm,hw'⟩ := charts t.val t.property
    let ξ : C(ℝ,ℝ) := ⟨fun z => (lc t.val+dc t.val*z-(o+u*(P.start+t.val)))/w,by fun_prop⟩
    have test : j t.val 0=(ψ 0).comp ξ := by
      ext z
      change ψ 0 ((P.lc+P.vc*t.val+(P.dc+P.ec*t.val)*z-(base+u*t.val))/w)=ψ 0 _
      apply congrArg (ψ 0)
      change _=(P.lc+P.vc*t.val+(P.dc+P.ec*t.val)*z-(o+u*(P.start+t.val)))/w
      dsimp only [base]; ring
    unfold pair jointTubePair
    simp only [hl,hd,hm,hw']
    rw [test]
    rfl
  have ht : projIcc 0 T.val T.property T.val=terminalTime T := projIcc_of_mem T.property ⟨T.property,le_rfl⟩
  have h0 : projIcc 0 T.val T.property 0=initialTime T := projIcc_of_mem T.property ⟨le_rfl,T.property⟩
  dsimp only at HE
  erw [h0,ht,P.W.initial,P.V.physical_terminal,intervalIntegral.integral_of_le T.property] at HE
  have eb := ep (terminalTime T) (P.W.path (terminalTime T)) P.g
  have ea := ep (initialTime T) P.f (P.V.physicalPath (initialTime T))
  simp only [initialTime,add_zero] at ea
  rw [mul_assoc] at cost
  exact (congrArg₂ (fun x y : ℝ => |x-y|) eb.symm ea.symm).trans_le ((congrArg abs HE).trans_le cost)
end JointWallLeaf
end KS.Stability
