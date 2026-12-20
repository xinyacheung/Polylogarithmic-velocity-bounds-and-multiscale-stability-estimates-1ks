import KS.Stability.JointWalls.ShallowRestartRoom
import KS.Stability.JointWalls.ShallowReentryLayer
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The actual terminal shallow inequality installs the next observation
with its own reusable cap and full one-age lookback at every clipped
child point. Only the fixed local parent-contraction theorem is required. -/
theorem joint_wall_shallow_birth {κ D C c : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤D) (budget : 4+κ<D*(κ/2000)) (C1 : 1≤C) (cp : 0<c) (c1 : c≤1)
    (parent : let d:=min (1/4:ℝ) (c^4);∃ F η : ℝ,0<η ∧ KSLocalParentContraction C d (c*d^5) F η) :
    ∀ᶠ V : ℝ in atTop,
    let r := V^(-(1/3:ℝ))
    let h := r^4*V^(D+4/3)
    let M := (r^3)⁻¹
    let σ := V^(-κ)
    let v := V^(1-κ/2000)
    let rc := v^(-(1/3:ℝ))
    ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch a b l u x₀ G T W θ : ℝ),
    0≤T → 64*T≤h*σ → 0<W → 256*W≤h*M*σ → |G-(x₀+p*(b-epoch))|≤W →
    a≤b-h → 0<a-4*r^4 → x₀∈Ioo (l+4*h*M) (u-4*h*M) →
    (∀ s∈Icc (a-4*r^4) b,∀ z∈Icc (l-8*r) (u+8*r),|physicalKSGalileanVelocity φ hφ p epoch s z|≤M) →
    let F:=physicalKSGalileanHeight φ hφ p epoch
    F b x₀-twoFootEnvelopeIn (F b) h l u x₀≤h*M^2*σ →
    ∃ (q : ℝ) (j : PhysicalFiniteHeightLayer φ hφ) (P : ObservedAncestorProtection j),
      let center := fun s=>G+(p+q)*(s-b)
      |q|≤M ∧ j.speed=p+q ∧ j.epoch=b ∧ j.age=v^D ∧ j.θ=θ ∧ (j.L:ℝ)=v ∧
      (∀ s∈Ioo (b-T) b,∀ x,|x-center s|≤3*W → (s,x)∈P.domain 0 0) ∧
      (∀ s∈Icc (b-T) b,∀ x,|x-center s|≤4*W+4*(v^D)*v → ProtectedActualFootPast φ hφ (p+q) s x v) ∧
      ∀ t∈Icc (b-T) b,∀ x, |x-center t|≤3*W →
        let y:=x-(p+q)*(t-b)
        0<t-j.age-4*rc^4 ∧ j.a≤t-j.age-4*rc^4 ∧ t≤j.b ∧
        y∈Ioo (j.u+8*j.age*v) (j.v-8*j.age*v) ∧
        ∀ s∈Icc (t-j.age-4*rc^4) t,∀ z∈Icc (j.u-8*rc) (j.v+8*rc),
          |physicalKSGalileanVelocity φ hφ j.speed j.epoch s z|≤v := by
  filter_upwards [joint_wall_shallow_restart_room (N:=8) hk hk₁ D1 (by norm_num) budget C1 cp c1 parent,
    eventually_ge_atTop (1:ℝ)] with V room hV
  intro r h M σ v rc φ hφ p epoch a b l u x₀ G T W θ T0 ts W0 ws off old early inner cap F shallow
  obtain ⟨pos,q,shift,tube⟩ := room φ hφ p epoch a b l u x₀ G T W T0 ts W0.le ws off old early inner cap shallow
  have v1 : 1≤v := Real.one_le_rpow hV (by linarith only [hk₁])
  obtain ⟨j,P,js,je,jh,jθ,jv,domain,past,next⟩ := joint_wall_shallow_reentry_layer φ hφ
    (b-T) b (p+q) G W v D θ (sub_le_self _ T0) W0 v1 pos tube
  refine ⟨q,j,P,shift,js,je,jh,jθ,jv,domain,past,?_⟩
  rw [jh]
  exact next
end KS.Stability