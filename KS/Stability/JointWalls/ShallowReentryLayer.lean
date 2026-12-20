import KS.Stability.JointWalls.ShallowPhysicalLayer
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Every later endpoint on this particular shallow child admits the full
one-age lookback and spatial margin required for another shallow/deep
decision on exactly the physical layer chosen at its birth. -/
theorem joint_wall_shallow_reentry_layer (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (a b p G W v d θ : ℝ) (ab : a≤b) (hW : 0<W) (hv : 1≤v) :
    let rc := v^(-(1/3:ℝ))
    let age := v^d
    let A := a-(8*v^(d+2/3)+4*rc^4)
    let center := fun s=>G+p*(s-b)
    0<A → (∀ s∈Icc A b,∀ z,|z-center s|≤4*W+8*v^(d+5/3)+8*rc → |physicalKSHeightSlope φ hφ s z-p|≤v) →
    ∃ (j : PhysicalFiniteHeightLayer φ hφ) (P : ObservedAncestorProtection j),
      j.speed=p ∧ j.epoch=b ∧ j.age=age ∧ j.θ=θ ∧ (j.L:ℝ)=v ∧
      (∀ s∈Ioo a b,∀ x,|x-center s|≤3*W → (s,x)∈P.domain 0 0) ∧
      (∀ s∈Icc a b,∀ x,|x-center s|≤4*W+4*age*v → ProtectedActualFootPast φ hφ p s x v) ∧
      ∀ t∈Icc a b,∀ x, |x-center t|≤3*W →
        let x₀:=x-p*(t-b)
        0<t-age-4*rc^4 ∧ j.a≤t-age-4*rc^4 ∧ t≤j.b ∧
        x₀∈Ioo (j.u+8*age*v) (j.v-8*age*v) ∧
        ∀ s∈Icc (t-age-4*rc^4) t,∀ z∈Icc (j.u-8*rc) (j.v+8*rc),
          |physicalKSGalileanVelocity φ hφ j.speed j.epoch s z|≤v := by
  intro rc age A center pos cap
  obtain ⟨j,P,js,je,ja,jb,jh,jθ,jv,pc,pd,jl,jr,buf,domain,past⟩ :=
    joint_wall_shallow_physical_layer_buffered φ hφ a b p G W v d θ ab hW hv pos cap
  refine ⟨j,P,js,je,jh,jθ,jv,domain,past,?_⟩
  intro t ht x hx x₀
  have vp := zero_lt_one.trans_le hv
  have aged : age≤v^(d+2/3) := Real.rpow_le_rpow_of_exponent_le hv (by linarith)
  have agePos : 0<age := Real.rpow_pos_of_pos vp _
  have early : A≤t-age-4*rc^4 := by dsimp only [A];linarith only [ht.1,aged,agePos]
  have centered : x₀-G=x-center t := by dsimp only [x₀,center];ring
  have bounds := abs_le.mp hx
  refine ⟨pos.trans_le early,ja.trans_le early,ht.2.trans_eq jb.symm,?_,?_⟩
  · rw [jl,jr]
    exact ⟨by linarith only [centered,bounds.1,hW],by linarith only [centered,bounds.2,hW]⟩
  · intro s hs z hz
    rw [js,je]
    exact buf s ⟨early.trans hs.1,hs.2.trans ht.2⟩ z hz
end KS.Stability