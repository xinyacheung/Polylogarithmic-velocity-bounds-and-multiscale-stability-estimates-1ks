import KS.Stability.JointWalls.RootPhysicalLayer
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The same root observer must already run one full age before its first
complete stopping slice. The single entrance segment pays that lookback;
all later root windows, including the first, may use this fixed observer. -/
theorem joint_wall_root_reentry_layer (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (a b R V d α : ℝ) (ab : a≤b) (hR : 0<R) (hv : 1≤V) :
    let r:=V^(-(1/3:ℝ))
    let age:=V^d
    let A:=a-age-4*r^4
    0<A → (∀ s∈Icc A b,∀ z,|physicalKSHeightSlope φ hφ s z|≤V) →
    ∃ (j : PhysicalFiniteHeightLayer φ hφ) (P : ObservedAncestorProtection j),
      j.speed=0 ∧ j.epoch=0 ∧ j.age=age ∧ j.θ=V^(-2/3-α) ∧ (j.L:ℝ)=V ∧
      (∀ s∈Ioo a b,∀ x∈Icc (-3*R) (3*R),(s,x)∈P.domain 0 0) ∧
      (∀ t∈Icc a b,∀ x,ProtectedActualFootPast φ hφ 0 t x V) ∧
      ∀ t∈Icc a b,∀ x∈Icc (-3*R) (3*R),
        0<t-age-4*r^4 ∧ j.a≤t-age-4*r^4 ∧ t≤j.b ∧
        x∈Ioo (j.u+8*age*V) (j.v-8*age*V) ∧
        ∀ s∈Icc (t-age-4*r^4) t,∀ z∈Icc (j.u-8*r) (j.v+8*r),
          |physicalKSGalileanVelocity φ hφ j.speed j.epoch s z|≤V := by
  intro r age A pos slope
  have vp := zero_lt_one.trans_le hv
  have ap : 0<age := Real.rpow_pos_of_pos vp _
  have Ar : A≤a-4*r^4 := by dsimp only [A];linarith only [ap]
  have Aa := Ar.trans (sub_le_self _ (by positivity))
  obtain ⟨j,P,js,je,ja,jb,jl,jr,jh,jθ,jv,pc,pd⟩ := joint_wall_physical_layer_construction
    φ hφ 0 0 A b (-3*R-1) (3*R+1) age (V^(-2/3-α)) V pos (Aa.trans ab) (by linarith only [hR]) ap vp (by
      intro s hs x _
      simpa only [physicalKSGalileanVelocity,zero_mul,add_zero,sub_zero] using slope s hs x)
  refine ⟨j,P,js,je,jh,jθ,jv,?_,?_,?_⟩
  · intro s hs x hx
    change (s,x+0*(s-0)-j.speed*(s-j.epoch))∈Ioo j.a j.b ×ˢ Ioo P.c P.d
    rw [js,je,ja,jb,pc,pd,zero_mul,add_zero,sub_zero]
    exact ⟨⟨Aa.trans_lt hs.1,hs.2⟩,by constructor <;> linarith only [hx.1,hx.2]⟩
  · intro t ht x
    have rad : V^(-1/3:ℝ)=r := by dsimp only [r];congr 1;norm_num
    have H := joint_wall_true_moving_foot_past φ hφ a b 0 0 x 0 V hv
    dsimp only at H
    rw [rad] at H
    have Q := H (pos.trans_le Ar)
      (fun s hs z _=>by simpa only [sub_zero] using slope s ⟨Ar.trans hs.1,hs.2⟩ z) t ht x
    apply Q
    simp only [zero_mul,add_zero,sub_self,abs_zero,le_refl]
  · intro t ht x hx
    have early : A≤t-age-4*r^4 := by dsimp only [A];linarith only [ht.1]
    refine ⟨pos.trans_le early,ja.trans_le early,ht.2.trans_eq jb.symm,?_,?_⟩
    · rw [jl,jr]
      exact ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    · intro s hs z _
      simpa only [js,je,physicalKSGalileanVelocity,zero_mul,add_zero,sub_zero] using slope s ⟨early.trans hs.1,hs.2.trans ht.2⟩ z
end KS.Stability