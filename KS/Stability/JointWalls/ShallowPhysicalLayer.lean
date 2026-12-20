import KS.Stability.JointWalls.PhysicalLayerConstruction
import KS.Stability.JointWalls.TrueMovingFootPast
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The buffered velocity region returned by the true shallow step
installs the next finite observation once, gives its strict interior
protection on the entire clipped child, and supplies the natural physical
past at every point within four foot reaches of that child. -/
theorem joint_wall_shallow_physical_layer_buffered (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (a b p G W v d θ : ℝ) (ab : a≤b) (hW : 0<W) (hv : 1≤v) :
    let rc := v^(-(1/3:ℝ))
    let age := v^d
    let A := a-(8*v^(d+2/3)+4*rc^4)
    let center := fun s=>G+p*(s-b)
    0<A → (∀ s∈Icc A b,∀ z,|z-center s|≤4*W+8*v^(d+5/3)+8*rc → |physicalKSHeightSlope φ hφ s z-p|≤v) →
    ∃ (j : PhysicalFiniteHeightLayer φ hφ) (P : ObservedAncestorProtection j),
      j.speed=p ∧ j.epoch=b ∧ j.a=A ∧ j.b=b ∧ j.age=age ∧ j.θ=θ ∧ (j.L:ℝ)=v ∧
      P.c=G-4*W ∧ P.d=G+4*W ∧ j.u=G-4*W-8*age*v ∧ j.v=G+4*W+8*age*v ∧
      (∀ s∈Icc A b,∀ z∈Icc (j.u-8*rc) (j.v+8*rc),|physicalKSGalileanVelocity φ hφ p b s z|≤v) ∧
      (∀ s∈Ioo a b,∀ x,|x-center s|≤3*W → (s,x)∈P.domain 0 0) ∧
      (∀ s∈Icc a b,∀ x,|x-center s|≤4*W+4*age*v → ProtectedActualFootPast φ hφ p s x v) := by
  intro rc age A center pos cap
  have vp := zero_lt_one.trans_le hv
  have rp : 0≤rc := Real.rpow_nonneg vp.le _
  have ap : 0<age := Real.rpow_pos_of_pos vp _
  have big : age*v≤v^(d+5/3) := by
    calc
      age*v=v^(d+1) := by rw [Real.rpow_add vp,Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hv (by linarith)
  have past : A≤a-4*rc^4 := by
    dsimp only [A]
    linarith only [Real.rpow_nonneg vp.le (d+2/3)]
  have Aa := past.trans (sub_le_self _ (by positivity))
  obtain ⟨j,P,js,je,ja,jb,jl,jr,jh,jθ,jv,pc,pd⟩ := joint_wall_physical_layer_construction
    φ hφ p b A b (G-4*W) (G+4*W) age θ v pos (Aa.trans ab) (by linarith) ap vp (by
      intro s hs z hz
      have reach : |z-G|≤4*W+8*age*v := abs_le.mpr ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
      have diff : z+p*(s-b)-center s=z-G := by dsimp only [center];ring
      apply cap s hs (z+p*(s-b))
      rw [diff]
      linarith only [reach,big,rp])
  refine ⟨j,P,js,je,ja,jb,jh,jθ,jv,pc,pd,jl,jr,?_,?_,?_⟩
  · intro s hs z hz
    rw [jl,jr] at hz
    have reach : |z-G|≤4*W+8*age*v+8*rc := abs_le.mpr ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
    apply cap s hs (z+p*(s-b))
    rw [show z+p*(s-b)-center s=z-G by dsimp only [center];ring]
    linarith only [reach,big]
  · intro s hs x hx
    change (s,x+0*(s-0)-j.speed*(s-j.epoch))∈Ioo j.a j.b ×ˢ Ioo P.c P.d
    rw [js,je,ja,jb,pc,pd,zero_mul,add_zero]
    have dist := abs_le.mp hx
    dsimp only [center] at dist
    exact ⟨⟨Aa.trans_lt hs.1,hs.2⟩,⟨by linarith only [dist.1,hW],by linarith only [dist.2,hW]⟩⟩
  · have rad : v^(-1/3:ℝ)=rc := by dsimp only [rc];congr 1;norm_num
    have H := joint_wall_true_moving_foot_past φ hφ a b p b G (4*W+4*age*v) v hv
    dsimp only at H
    rw [rad] at H
    apply H (pos.trans_le past)
    intro s hs x hx
    apply cap s ⟨past.trans hs.1,hs.2⟩ x
    linarith only [hx,big,mul_nonneg ap.le vp.le]
theorem joint_wall_shallow_physical_layer (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (a b p G W v d θ : ℝ) (ab : a≤b) (hW : 0<W) (hv : 1≤v) :
    let rc := v^(-(1/3:ℝ))
    let age := v^d
    let A := a-(8*v^(d+2/3)+4*rc^4)
    let center := fun s=>G+p*(s-b)
    0<A → (∀ s∈Icc A b,∀ z,|z-center s|≤4*W+8*v^(d+5/3)+8*rc → |physicalKSHeightSlope φ hφ s z-p|≤v) →
    ∃ (j : PhysicalFiniteHeightLayer φ hφ) (P : ObservedAncestorProtection j),
      j.speed=p ∧ j.epoch=b ∧ j.a=A ∧ j.b=b ∧ j.age=age ∧ j.θ=θ ∧ (j.L:ℝ)=v ∧
      P.c=G-4*W ∧ P.d=G+4*W ∧
      (∀ s∈Ioo a b,∀ x,|x-center s|≤3*W → (s,x)∈P.domain 0 0) ∧
      (∀ s∈Icc a b,∀ x,|x-center s|≤4*W+4*age*v → ProtectedActualFootPast φ hφ p s x v) := by
  intro rc age A center pos cap
  obtain ⟨j,P,js,je,ja,jb,jh,jθ,jv,pc,pd,_,_,_,domain,past⟩ :=
    joint_wall_shallow_physical_layer_buffered φ hφ a b p G W v d θ ab hW hv pos cap
  exact ⟨j,P,js,je,ja,jb,jh,jθ,jv,pc,pd,domain,past⟩
end KS.Stability