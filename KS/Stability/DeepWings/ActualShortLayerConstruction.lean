import KS.Stability.PhysicalSpace.ActualFiniteAncestorWeight
import KS.Stability.Reverse.JointLocalPhysicalLongShort

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- View the actual macro background as a short-age finite layer.
The spatial slope cap is exactly the protected physical amplitude
V, not a time-regularity or inherited parent-layer constant. -/
theorem actual_deep_wing_construct_short_layer (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) {p epoch a b u v h V r : ℝ}
    (ab : a≤b) (uv : u≤v) (hp : 0<h) (rp : 0<r) (rs : r^2≤1)
    (old : 0<a-4*r^4) (scale : (r^3)⁻¹=V)
    (cap : ∀ t∈Icc (a-4*r^4) b,∀ x∈Icc (u-8*r) (v+8*r),
      |physicalKSGalileanVelocity φ hφ p epoch t x|≤V) :
    ∃ j : PhysicalFiniteHeightLayer φ hφ,
      j.speed=p ∧ j.epoch=epoch ∧ j.a=a ∧ j.b=b ∧ j.u=u ∧ j.v=v ∧
        j.age=h ∧ (j.L:ℝ)=V := by
  obtain ⟨J,J1,jet⟩:=physicalKS_galilean_rectangle_jets_of_protected_amplitude
  have vp : 0<V := scale ▸ inv_pos.mpr (pow_pos rp 3)
  have ap : 0<a := by linarith only [old,pow_nonneg rp.le 4]
  have sub (t x : ℝ) (ht : t∈Icc a b) (hx : x∈Icc u v) :=
    cap t ⟨by linarith only [ht.1,pow_nonneg rp.le 4],ht.2⟩ x
      ⟨by linarith only [hx.1,rp],by linarith only [hx.2,rp]⟩
  have field (t : ℝ) (ht : t∈Icc a b) (x : ℝ) (hx : x∈Icc u v) :
      |physicalKSGalileanVelocity φ hφ p epoch t x|≤V ∧
      |deriv (physicalKSHeightSlope φ hφ t) (x+p*(t-epoch))|≤J/r^4 ∧
      |iteratedDeriv 3 (physicalKSHeightSlope φ hφ t) (x+p*(t-epoch))|≤J/r^6 := by
    have H := jet φ hφ p epoch rp rs old (fun τ hτ z hz=>by rw [scale]; exact cap τ hτ z hz) t ht x hx
    exact ⟨sub t x ht hx,by simpa only [iteratedDeriv_one] using H 1 (by decide),H 3 (by decide)⟩
  obtain ⟨space,time⟩:=physicalKS_galilean_height_rectangle_bounds φ hφ p epoch ap field
  let L : ℝ≥0 := ⟨V,vp.le⟩
  let K : ℝ≥0 := ⟨J/r^4+J/r^6+V^2/2,by have jp := zero_lt_one.trans_le J1; positivity⟩
  let j : PhysicalFiniteHeightLayer φ hφ :=
    ⟨p,epoch,a,b,u,v,h,0,K,L,ab,uv,hp,
      fun x hx=>LipschitzOnWith.of_dist_le_mul fun x₁ h₁ x₂ h₂=>by
        change |physicalKSGalileanHeight φ hφ p epoch x₁ x-
          physicalKSGalileanHeight φ hφ p epoch x₂ x|≤(J/r^4+J/r^6+V^2/2)*|x₁-x₂|
        exact time x₁ h₁ x₂ h₂ x hx,
      space⟩
  exact ⟨j,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end KS.Stability
