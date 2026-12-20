import KS.Stability.JointWalls.PhysicalLayerConstruction
import KS.Stability.JointWalls.TrueMovingFootPast
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- One genuine unshifted finite root layer covers the entire static
box and all its chronological subwindows. The cutoff radius changes its
spatial rectangle alone. The layer slope, age, power and foot past use the
same global background amplitude. -/
theorem joint_wall_root_physical_layer (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (a b R V d α : ℝ) (ab : a≤b) (hR : 0<R) (hv : 1≤V) :
    let r:=V^(-1/3:ℝ)
    let age:=V^d
    0<a-4*r^4 →
    (∀ s∈Icc (a-4*r^4) b,∀ x,|physicalKSHeightSlope φ hφ s x|≤V) →
    ∃ (j : PhysicalFiniteHeightLayer φ hφ) (P : ObservedAncestorProtection j),
      j.speed=0 ∧ j.epoch=0 ∧ j.a=a ∧ j.b=b ∧ j.age=age ∧ j.θ=V^(-(2/3+α)) ∧ (j.L:ℝ)=V ∧
      (∀ s∈Ioo a b,∀ x∈Icc (-3*R) (3*R),(s,x)∈P.domain 0 0) ∧
      (∀ s∈Icc a b,∀ x,ProtectedActualFootPast φ hφ 0 s x V) := by
  intro r age early slope
  have vp := zero_lt_one.trans_le hv
  have e : a-4*r^4≤a := sub_le_self _ (by positivity)
  have c := joint_wall_physical_layer_construction φ hφ 0 0 a b (-3*R-1) (3*R+1) age
    (V^(-(2/3+α))) V (early.trans_le e) ab (by linarith only [hR]) (Real.rpow_pos_of_pos vp _) vp
  obtain ⟨j,P,js,je,ja,jb,jl,jr,jh,jθ,jv,pc,pd⟩ := c (by
    intro s hs x _
    simpa only [physicalKSGalileanVelocity,zero_mul,add_zero,sub_zero] using slope s ⟨e.trans hs.1,hs.2⟩ x)
  refine ⟨j,P,js,je,ja,jb,jh,jθ,jv,?_,?_⟩
  · intro s hs x hx
    change (s,x+0*(s-0)-j.speed*(s-j.epoch))∈Ioo j.a j.b ×ˢ Ioo P.c P.d
    rw [js,je,ja,jb,pc,pd,zero_mul,add_zero,sub_zero]
    exact ⟨hs,by constructor <;> linarith only [hx.1,hx.2]⟩
  · intro s hs x
    have H := joint_wall_true_moving_foot_past φ hφ a b 0 0 x 0 V hv early
      (fun t ht z _=>by simpa only [sub_zero] using slope t ht z) s hs x
    apply H
    simp only [zero_mul,add_zero,sub_self,abs_zero,le_refl]
end KS.Stability