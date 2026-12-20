import KS.Stability.JointWalls.TubeEndpoint
import KS.Stability.JointWalls.GlobalReserve
import KS.Stability.Estimates.ShellGraphProduct
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {Mc Mm : ℝ}
namespace JointWallLeaf
variable (P : JointWallLeaf φ hφ Mc Mm)
set_option maxHeartbeats 850000 in
def TubeGeometry (lc' dc' lm' dm' : ℝ → ℝ) (ψ : Fin 4 → C(ℝ,ℝ))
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
  0<P.start ∧ (∀ t∈Icc 0 T.val,0<dm t ∧ 0<dc t) ∧
    (∀ t∈Icc 0 T.val,Ioc (lc t) (lc t+dc t)⊆Ioc (lm t) (lm t+dm t)) ∧
    (∀ t∈Icc 0 T.val,lc' (P.start+t)=lc t ∧ dc' (P.start+t)=dc t ∧ lm' (P.start+t)=lm t ∧ dm' (P.start+t)=dm t) ∧
    (∀ i : Fin 3,∀ x,HasDerivAt (ψ i.castSucc) (ψ i.succ x) x) ∧
    (∀ i z,2 < |z| → ψ i z=0) ∧ 0<w ∧
    ((∀ r∈Icc 0 T.val,lc r=lm r) ∨ ∀ r∈Icc 0 T.val,lc r≤base+u*r-3*w) ∧
    ((∀ r∈Icc 0 T.val,lc r+dc r=lm r+dm r) ∨ ∀ r∈Icc 0 T.val,base+u*r+3*w≤lc r+dc r) ∧
    1≤k ∧ 0≤K1 ∧ 0≤K2 ∧
    (∀ r∈Icc 0 T.val,∀ z∈Icc (0:ℝ) 1, |j r 1 z|≤dc r*K1) ∧
    (∀ r∈Icc 0 T.val,∀ z∈Icc (0:ℝ) 1, |j r 2 z|≤(dc r)^2*K2) ∧
    (∀ r∈Icc 0 T.val,∀ z∈Icc (0:ℝ) 1,j r 1 z≠0 ∨ j r 2 z≠0 →
       let h := (lc r+dc r*z-lm r)/dm r
       δ≤L r h ∨ δ≤R r h) ∧
    (∀ r∈Icc 0 T.val,∀ z∈Icc (0:ℝ) 1,|physicalKSHeightSlope φ hφ (P.start+r) (lc r+dc r*z)-u|≤k^3)
end JointWallLeaf
set_option maxHeartbeats 850000 in
theorem joint_wall_tube_estimate {n : ℕ} (leaf : Fin n → JointWallLeaf φ hφ Mc Mm)
    (time : Fin (n+1) → ℝ) (f g : Fin (n+1) → CellL2)
    (L R : ℝ → ℝ) (o₁ o₂ u κ k : ℝ) (hk : 1≤k) (hκ : |κ|≤k) (ord : Monotone time)
    (clock : ∀ i,(leaf i).start=time i.castSucc ∧ (leaf i).start+(leaf i).duration.val=time i.succ)
    (forward : ∀ i,(leaf i).f=f i.castSucc ∧ (leaf i).W.path (terminalTime (leaf i).duration)=f i.succ)
    (reverse : ∀ i,(leaf i).V.physicalPath (initialTime (leaf i).duration)=g i.castSucc ∧ (leaf i).g=g i.succ)
    (pos : ∀ i,0<(leaf i).start)
    (width : ∀ i,let P := leaf i; ∀ t,0<affineWall P.duration P.dc P.ec t ∧ 0<affineWall P.duration P.dm P.em t)
    (charts : ∀ i,let P := leaf i; L P.start=P.lm ∧ R P.start-L P.start=P.dm ∧
      L (P.start+P.duration.val)=P.lm+P.vm*P.duration.val ∧
      R (P.start+P.duration.val)-L (P.start+P.duration.val)=P.dm+P.em*P.duration.val)
    (speed : ∀ i,let P := leaf i; ∀ t : TimeInterval P.duration,∀ y : Icc (0:ℝ) 1,
      let cap := fun l d v e => |physicalKSHeightSlope φ hφ (P.start+t.val)
        (affineWall P.duration l v t+affineWall P.duration d e t*y.val)-u|≤k^3
      cap P.lc P.dc P.vc P.ec ∧ cap P.lm P.dm P.vm P.em)
    (G : ℝ) (recv : motherEndpointEnergy L R o₁ o₂ u κ (time (Fin.last n)) (g (Fin.last n))≤2*G^2)
    (lc dc lm dm : ℝ → ℝ) (ψ : Fin 4 → C(ℝ,ℝ)) (o w K1 K2 δ : ℝ) (h1 : 0≤K1) (h2 : 0≤K2) (hG : 0≤G)
    (geom : ∀ i,(leaf i).TubeGeometry lc dc lm dm ψ o u w o₁ o₂ κ k K1 K2 δ) :
    let pair := jointTubePair lc dc lm dm (ψ 0) o u w
    |pair (time (Fin.last n)) (f (Fin.last n)) (g (Fin.last n))-pair (time 0) (f 0) (g 0)| ≤
      78*((6+k)*K1+2*K2)*Real.exp (129*k^4*(time (Fin.last n)-time 0)-δ)*‖f 0‖*G := by
  intro pair
  have K : 0≤(6+k)*K1+2*K2 := by
    have : 0≤k := by linarith
    positivity
  have B := joint_wall_global_reserve leaf time f g L R o₁ o₂ u κ k hk hκ ord clock forward reverse pos width charts speed G recv
  have S := joint_wall_partition leaf time f g pair o₁ o₂ u κ k (((6+k)*K1+2*K2)*Real.exp (-δ))
    (mul_nonneg K (Real.exp_pos _).le) clock forward reverse (by
      intro i
      obtain ⟨p,hp,hn,c,d,z,hw,left,right,hk',h1',h2',hx,hy,sep,cap⟩ := geom i
      exact (leaf i).tube_endpoint lc dc lm dm ψ o u w o₁ o₂ κ k K1 K2 δ p hp hn c d z hw left right hk' h1' h2' hx hy sep cap)
  apply S.trans
  rw [←mul_assoc]
  exact shell_graph_product _ _ _ _ _ _ _ _ (norm_nonneg _) hG K le_rfl B.1 B.2
end KS.Stability
