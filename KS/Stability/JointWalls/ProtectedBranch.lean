import KS.Stability.JointWalls.PointwiseGridAlternative
import KS.Stability.JointWalls.GridEconomy
import KS.Stability.FiniteIntervals.HLAdaptiveTree
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The active physical branch produces a pointwise deep receiver or a
next protected receiver on exactly the chosen moving strip. All large-grid
and compactness thresholds can be absorbed into the native first stop. -/
theorem joint_wall_protected_branch {κ D α : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤D) (budget : 4+κ<D*(κ/2000)) (Γ : ℝ) (hg : 0≤Γ) :
    ∃ ct cx cut : ℝ,0<ct ∧ 0<cx ∧ 2064*ct≤cx ∧ 16*Γ*ct≤cx ∧ 1≤cut ∧
    ∀ V,cut≤V → ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (p : HLProtectedReceiver φ hφ V D α) (t x G : ℝ),
    let j:=p.layer
    let T:=ct*j.age*V^(-κ)
    let W:=cx*j.age*V^(1-κ)
    let k:=(2*V)^(1/3:ℝ)
    t∈Icc p.start p.finish → |x-p.center t|≤3*p.width → |G-x|≤W →
    1≤k ∧ k^3=2*V ∧ 8≤W ∧ Γ*k^4*T+Real.log 2≤k*(W/4) ∧ 8*Γ*k^4*T≤k*W ∧
    ((∀ s∈Icc (t-T) t,∀ y, |y-(G+j.speed*(s-t))|≤3*W →
       j.age*V^(2-κ)/2≤j.bareObservation 0 0 s y) ∨
     ∃ (q : ℝ) (child : HLProtectedReceiver φ hφ (V^(1-κ/2000)) D α),
       |q|≤V ∧ child.layer.speed=j.speed+q ∧ child.layer.epoch=t ∧
       child.start=t-T ∧ child.finish=t ∧ child.width=W ∧ child.center=(fun s=>G+(j.speed+q)*(s-t))) := by
  obtain ⟨C,c,C1,cp,c1,fixed⟩:=local_true_fixed_parent_contraction
  obtain ⟨ct,cx,tp,xp,tiny,ratio,active⟩:=joint_wall_pointwise_grid_alternative (α:=α) hk hk₁ D1 budget C1 cp c1 fixed Γ hg
  obtain ⟨cut,ready⟩:=Filter.eventually_atTop.1 (active.and (joint_wall_grid_economy D1 hk₁ xp ratio))
  refine ⟨ct,cx,max 1 cut,tp,xp,tiny,ratio,le_max_left ..,?_⟩
  intro V high φ hφ p t x G j T W k ht hx off
  obtain ⟨classify,eco⟩:=ready V ((le_max_right ..).trans high)
  let r:=V^(-(1/3:ℝ))
  let y:=x-j.speed*(t-j.epoch)
  let g:=G-j.speed*(t-j.epoch)
  obtain ⟨early,past,latest,inner,cap⟩:=p.room t ht x hx
  have look : j.a≤t-j.age := by linarith only [past,show 0≤r^4 by positivity]
  have shift : |g-y|≤W := by simpa only [g,y,sub_sub_sub_cancel_right] using off
  have branch:=classify j t g y p.age early look latest shift inner cap
  obtain ⟨kp,cube,width,far,near⟩:=eco
  refine ⟨kp,cube,by simpa only [W,j,p.age] using width,by simpa only [T,W,j,p.age] using far,by simpa only [T,W,j,p.age] using near,?_⟩
  rcases branch with deep|⟨q,child,P,small,speed,epoch,age,weight,amp,domain,foot,room⟩
  · left
    intro s hs z hz
    apply deep s hs z
    rwa [show g+j.speed*(s-j.epoch)=G+j.speed*(s-t) by dsimp only [g];ring]
  · right
    have lab : g+j.speed*(t-j.epoch)=G:=sub_add_cancel ..
    simp only [lab] at domain foot room
    let next : HLProtectedReceiver φ hφ (V^(1-κ/2000)) D α:=
      ⟨child,P,t-T,t,(fun s=>G+(j.speed+q)*(s-t)),W,age,weight,amp,domain,
       by simpa only [speed] using foot,
       by simpa only [speed,epoch] using room⟩
    exact ⟨q,next,small,speed,epoch,rfl,rfl,rfl,rfl⟩
end KS.Stability