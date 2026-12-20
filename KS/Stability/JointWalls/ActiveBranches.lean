import KS.Stability.JointWalls.ProtectedBranch
import KS.Stability.JointWalls.ActiveReceiverIndex
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Actual outcome attached to one surviving lab-frame terminal window. -/
def JointWallChosenChild {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {V d α : ℝ}
    (p : HLProtectedReceiver φ hφ V d α) (t G T W κ u : ℝ) : Prop :=
  (u=p.layer.speed ∧ ∀ s∈Icc (t-T) t,∀ y, |y-(G+u*(s-t))|≤3*W →
     p.layer.age*V^(2-κ)/2≤p.layer.bareObservation 0 0 s y) ∨
  ∃ child : HLProtectedReceiver φ hφ (V^(1-κ/2000)) d α,
    child.layer.speed=u ∧ child.layer.epoch=t ∧ child.start=t-T ∧ child.finish=t ∧
    child.width=W ∧ child.center=(fun s=>G+u*(s-t))

/-- Classify all actual near receivers of one mother once. Every active
source/receiver pair finds its unique receiver and uses the same witness,
speed, and physical lower-amplitude child or deep certificate. -/
theorem joint_wall_active_branches {κ d α : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤d) (budget : 4+κ<d*(κ/2000)) (Γ : ℝ) (hg : 0≤Γ) :
    ∃ ct cx cut : ℝ,0<ct ∧ 0<cx ∧ 2064*ct≤cx ∧ 16*Γ*ct≤cx ∧ 1≤cut ∧
    ∀ V,cut≤V → ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (p : HLProtectedReceiver φ hφ V d α) (b base : ℝ) (L D : ℝ → ℝ),
    let j:=p.layer
    let T:=ct*j.age*V^(-κ)
    let W:=cx*j.age*V^(1-κ)
    let ℓ:=W/4
    let a:=b-T
    let k:=(2*V)^(1/3:ℝ)
    let grid:=fun s=>motherGridIndices (L s) (D s) (base+j.speed*s) ℓ
    let G:=fun i : ℤ=>base+(i:ℝ)*ℓ+ℓ/2+j.speed*b
    b∈Icc p.start p.finish → 0<D b → (∀ x∈Ioo (L b) (L b+D b), |x-p.center b|≤3*p.width) →
    1≤k ∧ k^3=2*V ∧ 8≤W ∧ Γ*k^4*T+Real.log 2≤k*ℓ ∧ 8*Γ*k^4*T≤k*W ∧
    ∃ (m : ℕ) (I Z : Fin m → ℤ) (u : Fin m → ℝ),Function.Injective I ∧
      (∀ j,I j∈grid b ∧ Z j∈grid a ∧ (I j-Z j).natAbs≤1 ∧ |u j-p.layer.speed|≤V ∧

        JointWallChosenChild p b (G (I j)) T W κ (u j)) ∧
      ∀ i∈grid b,∀ z∈grid a,(i-z).natAbs≤1 → ∃! j,I j=i := by
  obtain ⟨ct,cx,cut,tp,xp,tiny,ratio,cut1,branch⟩:=joint_wall_protected_branch (α:=α) hk hk₁ D1 budget Γ hg
  obtain ⟨m₀,eco⟩:=Filter.eventually_atTop.1 (joint_wall_grid_economy D1 hk₁ xp ratio)
  refine ⟨ct,cx,max cut m₀,tp,xp,tiny,ratio,cut1.trans (le_max_left ..),?_⟩
  intro V high φ hφ p b base L D j T W ℓ a k grid G bt wide inc
  have active:= (le_max_left cut m₀).trans high
  have v1:=cut1.trans active
  have vp:=zero_lt_one.trans_le v1
  have wp : 0<W:=mul_pos (mul_pos xp j.hAge) (Real.rpow_pos_of_pos vp _)
  have lp : 0<ℓ:=div_pos wp (by norm_num)
  obtain ⟨m,I,Z,w,inj,anchors,lookup⟩:=joint_wall_active_receiver_index (L a) (D a) (base+j.speed*a)
    (L b) (D b) (base+j.speed*b) ℓ wide lp
  obtain ⟨ks,cube,wsize,gap,saved⟩:=eco V ((le_max_right ..).trans high)
  refine ⟨ks,cube,by simpa only [W,j,p.age] using wsize,by simpa only [T,W,ℓ,j,p.age] using gap,by simpa only [T,W,j,p.age] using saved,?_⟩
  have classify (c : Fin m) : ∃ u : ℝ, |u-j.speed|≤V ∧
      JointWallChosenChild p b (G (I c)) T W κ u := by
    obtain ⟨_,_,_,site,close⟩:=anchors c
    have off : |G (I c)-w c|≤W := by
      have center : G (I c)=base+j.speed*b+(I c:ℝ)*ℓ+ℓ/2:=by dsimp only [G];ring
      rw [center]
      exact close.trans (by dsimp only [ℓ];linarith only [wp])
    obtain ⟨kp,cube,size,far,near,actual⟩:=branch V active p b (w c) (G (I c)) bt (inc _ site) off
    rcases actual with deep|⟨q,child,small,js,je,start,finish,width,center⟩
    · exact ⟨j.speed,by simpa only [sub_self,abs_zero] using vp.le,Or.inl ⟨rfl,deep⟩⟩
    · exact ⟨j.speed+q,by simpa only [add_sub_cancel_left] using small,
        Or.inr ⟨child,js,je,start,finish,width,center⟩⟩
  choose u proof using classify
  exact ⟨m,I,Z,u,inj,fun c=>⟨(anchors c).1,(anchors c).2.1,(anchors c).2.2.1,proof c⟩,lookup⟩
end KS.Stability