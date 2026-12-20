import KS.Stability.FiniteIntervals.HLTrueStoppedGrid
import KS.Stability.JointWalls.RootReentryLayer
import KS.Stability.Estimates.StoppedAmplitude
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- State passed to each physical descendant, expressed in laboratory coordinates. -/
structure HLProtectedReceiver (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (V D α : ℝ) where
  layer : PhysicalFiniteHeightLayer φ hφ
  protection : ObservedAncestorProtection layer
  start : ℝ
  finish : ℝ
  center : ℝ → ℝ
  width : ℝ
  age : layer.age=V^D
  weight : layer.θ=V^(-2/3-α)
  amplitude : (layer.L:ℝ)=V
  domain : ∀ t∈Ioo start finish,∀ x, |x-center t|≤3*width → (t,x)∈protection.domain 0 0
  foot : ∀ t∈Icc start finish,∀ x, |x-center t|≤4*width+4*(V^D)*V →
    ProtectedActualFootPast φ hφ layer.speed t x V
  room : ∀ t∈Icc start finish,∀ x, |x-center t|≤3*width →
    let r:=V^(-(1/3:ℝ))
    let y:=x-layer.speed*(t-layer.epoch)
    0<t-layer.age-4*r^4 ∧ layer.a≤t-layer.age-4*r^4 ∧ t≤layer.b ∧
    y∈Ioo (layer.u+8*layer.age*V) (layer.v-8*layer.age*V) ∧
    ∀ s∈Icc (t-layer.age-4*r^4) t,∀ z∈Icc (layer.u-8*r) (layer.v+8*r),
      |physicalKSGalileanVelocity φ hφ layer.speed layer.epoch s z|≤V

/-- Adaptive alternative at all sites of all descendants through the first
amplitude stop. Every deep payment is evaluated on the layer selected on
that branch, and every shallow successor retains actual protected foot past. -/
def HLAdaptiveTree {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {D α : ℝ}
    (ct cx κ m : ℝ) : ℕ → (V : ℝ) → HLProtectedReceiver φ hφ V D α → Prop
  | 0, V, _ => V<m
  | n+1, V, parent =>
    m≤V ∧ ∀ t∈Icc parent.start parent.finish,∀ x, |x-parent.center t|≤3*parent.width →
    let j:=parent.layer
    let T:=ct*j.age*V^(-κ)
    let W:=cx*j.age*V^(1-κ)
    ∀ G, |G-x|≤W →
    let l:=G-j.speed*(t-j.epoch)-3*W
    let u:=G-j.speed*(t-j.epoch)+3*W
    (∀ Y : ℝ×ℝ → ℝ, IntegrableOn (fun z=>(Y z)^2) (Icc (t-T) t ×ˢ Icc l u) →
      (V^(4/3-α-2*κ)/64)*(∫ z in Icc (t-T) t ×ˢ Icc l u,(Y z)^2) ≤
      ∫ z in Icc (t-T) t ×ˢ Icc l u,j.θ/2*j.observedGeometry 0 0 z.1 (z.2+j.speed*(z.1-j.epoch))*(Y z)^2) ∨
    ∃ (q : ℝ) (child : HLProtectedReceiver φ hφ (V^(1-κ/2000)) D α),
      |q|≤V ∧ child.layer.speed=j.speed+q ∧ child.layer.epoch=t ∧
      child.start=t-T ∧ child.finish=t ∧ child.width=W ∧ child.center=(fun s=>G+(j.speed+q)*(s-t)) ∧
      HLAdaptiveTree ct cx κ m n (V^(1-κ/2000)) child

theorem finite_HL_adaptive_tree {κ D α : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤D) (budget : 4+κ<D*(κ/2000)) (Γ : ℝ) (hg : 0≤Γ) :
    ∃ ct cx m : ℝ,0<ct ∧ 0<cx ∧ 2064*ct≤cx ∧ 16*Γ*ct≤cx ∧ 1<m ∧
    ∀ V₀ : ℝ,1≤V₀ → let A:=scaleAmplitude V₀ (κ/2000)
    ∃ N : ℕ,A N<m ∧ (∀ i<N,m≤A i) ∧
    ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} (parent : HLProtectedReceiver φ hφ V₀ D α),
      HLAdaptiveTree ct cx κ m N V₀ parent := by
  obtain ⟨ct,cx,tp,xp,tiny,ratio,large⟩ := finite_HL_true_stopped_grid (α:=α) hk hk₁ D1 budget Γ hg
  obtain ⟨threshold,grid⟩ := Filter.eventually_atTop.1 large
  let m:=max 2 threshold
  have hm : 1<m := (by norm_num : (1:ℝ)<2).trans_le (le_max_left ..)
  refine ⟨ct,cx,m,tp,xp,tiny,ratio,hm,?_⟩
  intro V₀ hV A
  obtain ⟨N,stop,active⟩ := scaleAmplitude_first_stop (g:=κ/2000) hV hm ⟨by linarith only [hk],by linarith only [hk₁]⟩
  refine ⟨N,stop,active,?_⟩
  intro φ hφ parent
  have descend : ∀ n i : ℕ, i+n=N → ∀ p : HLProtectedReceiver φ hφ (A i) D α,
      HLAdaptiveTree ct cx κ m n (A i) p := by
    intro n
    induction n with
    | zero =>
      intro i eqn p
      change A i<m
      have eqi : i=N := by omega
      simpa only [eqi] using stop
    | succ n ih =>
      intro i eqn p
      have im : m≤A i := active i (by omega)
      refine ⟨im,?_⟩
      intro t ht x hx j T W G off l u
      let V:=A i
      let r:=V^(-(1/3:ℝ))
      let v:=V^(1-κ/2000)
      let y:=x-j.speed*(t-j.epoch)
      let g:=G-j.speed*(t-j.epoch)
      obtain ⟨pos,old,upto,inside,pcap⟩ := p.room t ht x hx
      have look : j.a≤t-j.age := by linarith only [old,show 0≤r^4 by positivity]
      have near : |g-y|≤W := by simpa only [g,y,sub_sub_sub_cancel_right] using off
      have H := grid V ((le_max_right ..).trans im) j t g y p.age p.weight pos look upto near inside pcap
      rcases H with deep|⟨q,k,P,small,speed,epoch,age,weight,amp,domain,foot,room⟩
      · exact Or.inl deep
      · have lab : g+j.speed*(t-j.epoch)=G := sub_add_cancel .. 
        simp only [lab] at domain foot room
        let child : HLProtectedReceiver φ hφ v D α :=
          { layer:=k, protection:=P, start:=t-T, finish:=t, center:=fun s=>G+(j.speed+q)*(s-t), width:=W
            age:=age, weight:=weight, amplitude:=amp, domain:=domain,
            foot:=by simpa only [speed] using foot,
            room:=by simpa only [speed,epoch] using room }
        refine Or.inr ⟨q,child,small,speed,epoch,rfl,rfl,rfl,rfl,?_⟩
        have hnext : A (i+1)=v := scaleAmplitude_succ V₀ (κ/2000) i hV
        have childTree := ih (i+1) (by omega)
        rw [hnext] at childTree
        exact childTree child
  have top := descend N 0 (Nat.zero_add N)
  have init : A 0=V₀ := scaleAmplitude_zero .. 
  rw [init] at top
  exact top parent
end KS.Stability
