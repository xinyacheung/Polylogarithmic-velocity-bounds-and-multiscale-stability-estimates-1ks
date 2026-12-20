import KS.Stability.DeepWings.ActualPhysicalCoarseMacroWings
import KS.Stability.DeepWings.ActualFixedMarkerPrefix

open Set Filter MeasureTheory SchwartzMap
set_option maxHeartbeats 1400000
namespace KS.Stability

/-- All terminal ages in one actual macro window use the same fixed
coarse trajectories. Isolation is checked at the observation time,
but the underlying marker family and birth lattice are never reset. -/
theorem actual_deep_wing_coarse_macro_wings_all_ages {κ j : ℝ} (hk : 0<κ)
    (h1 : κ≤1) (hj : (211/200:ℝ)*κ<j) :
    ∀ᶠ V : ℝ in atTop,
    let r := V^(-(1/3:ℝ))
    let h := r^4*V^j
    let T₀ := h*V^(κ/3000)
    let rad := h*V*V^(κ/6000)
    let step := T₀*V^(1-κ/6000)
    ∀ (m : ℕ),0<m → (m:ℝ)≤V^(κ/12000) →
    ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch s a b L R o : ℝ),
      0<s-h-4*r^4 → L≤R →
      a+(5*h+2*T₀)*V<L-V*(2*T₀) → R+V*(2*T₀)<b-(5*h+2*T₀)*V →
      (∀ t∈Icc (s-h-4*r^4) (s+2*T₀),∀ z∈Icc (a-8*r) (b+8*r),
        |physicalKSGalileanVelocity φ hφ p epoch t z|≤V) →
      let H := fun t => physicalKSGalileanHeight φ hφ p epoch (s+t)
      ∀ Y : ℤ→ℝ→ℝ,
        (∀ i : ℤ,o+i*step∈Icc L R → Y i 0=o+i*step ∧ AbsolutelyContinuousOnInterval (Y i) 0 (2*T₀) ∧
          (∀ t∈Icc 0 (2*T₀),∀ u∈Icc 0 (2*T₀), |Y i t-Y i u|≤V*|t-u|) ∧ actualFiniteMarkerVelocity H a b h (2*T₀) (Y i)) →
        ∀ T∈Icc T₀ (2*T₀),
        ∀ i₀ : ℤ,o+i₀*step∈Icc L R → i₀%(m:ℤ)=0 →
        let z := Y i₀ T
        let shift := p*(s+T-epoch)
        let G := fun x => physicalKSHeight φ hφ (s+T) x-p*x
        L≤z-4*rad-2*h*V-V*T → z+4*rad+2*h*V+V*T≤R →
        (∀ i : ℤ,o+i*step∈Icc L R → i%(m:ℤ)=0 → Y i T=z ∨ 4*rad+2*h*V< |Y i T-z|) →
        ∀ q∈({(z+2*h*V,z+4*rad),(z-4*rad,z-2*h*V)} : Set (ℝ×ℝ)),
        ∀ x∈Icc (q.1-h*V+shift) (q.2+h*V+shift),
        ∀ y∈Icc (q.1-h*V+shift) (q.2+h*V+shift),
        ∀ v w : ℝ,v∈Icc (a+shift) (b+shift) → w∈Icc (a+shift) (b+shift) →
        (∀ f∈Icc (a+shift) (b+shift),shallowForesightAction G h x v≤shallowForesightAction G h x f) →
        (∀ f∈Icc (a+shift) (b+shift),shallowForesightAction G h y w≤shallowForesightAction G h y f) →
        |(x-v)/h-(y-w)/h|≤2*V^(1-κ/12000) := by
  filter_upwards [actual_deep_wing_physical_coarse_macro_wings hk h1 hj,
    eventually_ge_atTop (1:ℝ)] with V Vpay V1
  intro r h T₀ rad step m mp mmax φ hφ p epoch s a b L R o past LR farL farR cap H Y grid T age
  have Vp := zero_lt_one.trans_le V1
  have T₀p : 0<T₀ := by dsimp only [T₀,h,r]; positivity
  have Tp : 0≤T := T₀p.le.trans age.1
  have d := mul_le_mul_of_nonneg_left age.2 Vp.le
  have lroom : a+(5*h+T)*V<L-V*T := by nlinarith only [farL,d]
  have rroom : R+V*T<b-(5*h+T)*V := by nlinarith only [farR,d]
  have vcap : ∀ t∈Icc (s-h-4*r^4) (s+T),∀ x∈Icc (a-8*r) (b+8*r),
      |physicalKSGalileanVelocity φ hφ p epoch t x|≤V := by
    intro t ht x hx
    exact cap t ⟨ht.1,ht.2.trans (add_le_add le_rfl age.2)⟩ x hx
  have small := actual_deep_wing_fixed_marker_prefix H a b h L R o step V Y Tp age.2 grid
  exact Vpay m mp mmax T age φ hφ p epoch s a b L R o past LR lroom rroom vcap Y small

end KS.Stability