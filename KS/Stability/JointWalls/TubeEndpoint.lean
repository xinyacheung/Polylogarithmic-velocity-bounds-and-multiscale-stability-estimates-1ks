import KS.Stability.JointWalls.LeafShell
import KS.Stability.PhysicalSpace.ActualPhysicalTubeMovingShell
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
noncomputable def jointTubePair (lc dc lm dm : ℝ → ℝ) (ψ : C(ℝ,ℝ)) (o u w t : ℝ) (f g : CellL2) :=
  let ξ : C(ℝ,ℝ) := ⟨fun z => (lc t+dc t*z-(o+u*t))/w,by fun_prop⟩
  inner ℝ (wallCoordinateTransfer (lc t) (dc t) (lm t) (dm t) (cellMulC (ψ.comp ξ) f)) g
namespace JointWallLeaf
variable {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {Mc Mm : ℝ} (P : JointWallLeaf φ hφ Mc Mm)
set_option maxHeartbeats 850000 in
def TubeEndpoint (lc' dc' lm' dm' : ℝ → ℝ) (ψ : Fin 4 → C(ℝ,ℝ))
    (o u w o₁ o₂ κ k K1 K2 δ : ℝ) : Prop :=
  let T := P.duration
  let lm := movingWall P.lm P.vm
  let lc := movingWall P.lc P.vc
  let dm := movingWall P.dm P.em
  let dc := movingWall P.dc P.ec
  let base := o+u*P.start
  let j := tubeCutJetFamily ψ P.lc P.dc P.vc P.ec base u w
  let _dj := tubeCutTimeJetFamily ψ P.lc P.dc P.vc P.ec base u w
  let A₁ := κ*(P.lm-(o₁+u*P.start)+(P.vm-u)*T.val)
  let A₂ := -κ*(P.lm-(o₂+u*P.start)+(P.vm-u)*T.val)
  let B := -κ*(P.vm-u)
  let C := κ*(P.dm+P.em*T.val)
  let D := -κ*P.em
  let age := fun r => (timeReverse T (projIcc 0 T.val T.property r)).val
  let L := fun r => normalizedAffineTilt (C+D*age r) (-(A₁+B*age r))
  let R := fun r => normalizedAffineTilt (-(C+D*age r)) (-(A₂-B*age r))
  let pair := jointTubePair lc' dc' lm' dm' (ψ 0) o u w
  0<P.start → (∀ t∈Icc 0 T.val,0<dm t ∧ 0<dc t) →
    (∀ t∈Icc 0 T.val,Ioc (lc t) (lc t+dc t)⊆Ioc (lm t) (lm t+dm t)) →
    (∀ t∈Icc 0 T.val,lc' (P.start+t)=lc t ∧ dc' (P.start+t)=dc t ∧ lm' (P.start+t)=lm t ∧ dm' (P.start+t)=dm t) →
    (∀ i : Fin 3,∀ x,HasDerivAt (ψ i.castSucc) (ψ i.succ x) x) →
    (∀ i z,2 < |z| → ψ i z=0) → 0<w →
    ((∀ r∈Icc 0 T.val,lc r=lm r) ∨ ∀ r∈Icc 0 T.val,lc r≤base+u*r-3*w) →
    ((∀ r∈Icc 0 T.val,lc r+dc r=lm r+dm r) ∨ ∀ r∈Icc 0 T.val,base+u*r+3*w≤lc r+dc r) →
    1≤k → 0≤K1 → 0≤K2 →
    (∀ r∈Icc 0 T.val,∀ z∈Icc (0:ℝ) 1, |j r 1 z|≤dc r*K1) →
    (∀ r∈Icc 0 T.val,∀ z∈Icc (0:ℝ) 1, |j r 2 z|≤(dc r)^2*K2) →
    (∀ r∈Icc 0 T.val,∀ z∈Icc (0:ℝ) 1,j r 1 z≠0 ∨ j r 2 z≠0 →
       let h := (lc r+dc r*z-lm r)/dm r
       δ≤L r h ∨ δ≤R r h) →
    (∀ r∈Icc 0 T.val,∀ z∈Icc (0:ℝ) 1,|physicalKSHeightSlope φ hφ (P.start+r) (lc r+dc r*z)-u|≤k^3) →
    |pair (P.start+T.val) (P.W.path (terminalTime T)) P.g-pair P.start P.f (P.V.physicalPath (initialTime T))|≤
      (((6+k)*K1+2*K2)*Real.exp (-δ))*(Real.sqrt P.child*Real.sqrt (P.mother o₁ o₂ u κ k))
set_option maxHeartbeats 850000 in
theorem tube_endpoint (lc' dc' lm' dm' : ℝ → ℝ) (ψ : Fin 4 → C(ℝ,ℝ)) (o u w o₁ o₂ κ k K1 K2 δ : ℝ) :
    P.TubeEndpoint lc' dc' lm' dm' ψ o u w o₁ o₂ κ k K1 K2 δ := by
  unfold TubeEndpoint
  intro T lm lc dm dc base j dj A₁ A₂ B C D age L R pair hs hp hn charts hψ hz hw left right hk h1 h2 hx hy hsep hU
  have wall (l v t : ℝ) : HasDerivAt (movingWall l v) v t := by
    simpa [movingWall] using ((hasDerivAt_id t).const_mul v).const_add l
  obtain ⟨iS,HE⟩ := actual_physical_tube_moving_shell (T := T) lm lc dm dc P.vm P.vc P.em P.ec Mc Mm P.f P.g
    P.W P.V hs hp hn (fun t _ => ⟨wall ..,wall ..,wall ..,wall ..⟩) 0 T.val le_rfl T.property le_rfl ψ hψ hz
    P.lc P.dc base u w hw (fun _ _ => ⟨rfl,rfl⟩) left right
  have hqt (r : ℝ) (hr : r∈Icc 0 T.val) (z : ℝ) : dj r 0 z=(P.vc+P.ec*z-u)/(dc r)*j r 1 z := by
    change ((P.vc+P.ec*z-u)/w)*ψ 1 _=(P.vc+P.ec*z-u)/(dc r)*((dc r/w)*ψ 1 _)
    field_simp [hw.ne',(hp r hr).2.ne']
  have cost := P.shell_bound o₁ o₂ u κ k K1 K2 δ (fun r => j r 1) (fun r => j r 2) (fun r => dj r 0)
    hs hp hn hk h1 h2 hx hy hsep hqt hU ((intervalIntegrable_iff_integrableOn_Ioc_of_le T.property).mp iS)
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
  exact (congrArg₂ (fun x y : ℝ => |x-y|) eb.symm ea.symm).trans_le ((congrArg abs HE).trans_le cost)
end JointWallLeaf
end KS.Stability
