import KS.Stability.JointWalls.GridAlternative
import KS.Stability.FiniteIntervals.HLTrueShallowChildTube
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Each real stopped strip admits damping or an actual lower-amplitude
protected observer with a new layer and genuine next-step foot past. -/
theorem finite_HL_true_stopped_grid {κ D α : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤D) (budget : 4+κ<D*(κ/2000))
    (Γ : ℝ) (hg : 0≤Γ) :
    ∃ ct cx : ℝ,0<ct ∧ 0<cx ∧ 2064*ct≤cx ∧ 16*Γ*ct≤cx ∧ ∀ᶠ V : ℝ in atTop,
    let r:=V^(-(1/3:ℝ))
    let v:=V^(1-κ/2000)
    let rc:=v^(-(1/3:ℝ))
    ∀ {φ : H1} {hφ} (j : PhysicalFiniteHeightLayer φ hφ) (b G x₀ : ℝ),
    let T:=ct*j.age*V^(-κ)
    let W:=cx*j.age*V^(1-κ)
    let a:=b-T
    let lab:=G+j.speed*(b-j.epoch)
    j.age=V^D → j.θ=V^(-2/3-α) → 0<b-j.age-4*r^4 → j.a≤b-j.age → b≤j.b →
    |G-x₀|≤W → x₀∈Ioo (j.u+8*j.age*V) (j.v-8*j.age*V) →
    (∀ s∈Icc (b-j.age-4*r^4) b,∀ z∈Icc (j.u-8*r) (j.v+8*r),|physicalKSGalileanVelocity φ hφ j.speed j.epoch s z|≤V) →
    (∀ Y : ℝ×ℝ → ℝ,IntegrableOn (fun z=>(Y z)^2) (Icc a b ×ˢ Icc (G-3*W) (G+3*W)) →
      (V^(4/3-α-2*κ)/64)*(∫ z in Icc a b ×ˢ Icc (G-3*W) (G+3*W),(Y z)^2) ≤
      ∫ z in Icc a b ×ˢ Icc (G-3*W) (G+3*W),j.θ/2*j.observedGeometry 0 0 z.1 (z.2+j.speed*(z.1-j.epoch))*(Y z)^2) ∨
    ∃ (q : ℝ) (k : PhysicalFiniteHeightLayer φ hφ) (P : ObservedAncestorProtection k),
      let center:=fun s=>lab+(j.speed+q)*(s-b)
      |q|≤V ∧ k.speed=j.speed+q ∧ k.epoch=b ∧ k.age=v^D ∧ k.θ=v^(-2/3-α) ∧ (k.L:ℝ)=v ∧
      (∀ s∈Ioo a b,∀ x,|x-center s|≤3*W → (s,x)∈P.domain 0 0) ∧
      (∀ s∈Icc a b,∀ x,|x-center s|≤4*W+4*(v^D)*v → ProtectedActualFootPast φ hφ (j.speed+q) s x v) ∧
      ∀ t∈Icc a b,∀ x, |x-center t|≤3*W →
        let y:=x-(j.speed+q)*(t-b)
        0<t-k.age-4*rc^4 ∧ k.a≤t-k.age-4*rc^4 ∧ t≤k.b ∧
        y∈Ioo (k.u+8*k.age*v) (k.v-8*k.age*v) ∧
        ∀ s∈Icc (t-k.age-4*rc^4) t,∀ z∈Icc (k.u-8*rc) (k.v+8*rc),
          |physicalKSGalileanVelocity φ hφ k.speed k.epoch s z|≤v := by
  obtain ⟨C,c,C1,cp,c1,fixed⟩ := local_true_fixed_parent_contraction
  exact joint_wall_grid_alternative hk hk₁ D1 budget C1 cp c1 fixed Γ hg
end KS.Stability
