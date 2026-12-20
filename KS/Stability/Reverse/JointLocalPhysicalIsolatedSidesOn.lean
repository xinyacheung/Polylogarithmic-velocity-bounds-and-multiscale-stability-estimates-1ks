import KS.Stability.Reverse.JointLocalPhysicalIsolatedGridOn
import KS.Stability.Reverse.JointLocalLabFeet
import KS.Stability.Reverse.JointLocalIsolatedSides
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- A single genuine fixed grid delivers both physical flanks of every
isolated central mark, on lab-shifted finite parents at the same time. -/
theorem reverse_joint_local_physical_isolated_sides_on {κ j : ℝ} (hk : 0<κ)
    (h1 : κ≤1) (hj : (211/200:ℝ)*κ<j) :
    ∃ B : ℝ,1≤B ∧ ∀ᶠ V : ℝ in atTop,
    let r := V^(-(1/3:ℝ))
    let h := r^4*V^j
    let M := (r^3)⁻¹
    ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch s T a b L R o step : ℝ),
      0<T → 0<step → 0<s-h-4*r^4 → L≤R →
      a+(5*h+T)*M<L-M*T → R+M*T<b-(5*h+T)*M →
      (∀ t∈Icc (s-h-4*r^4) (s+T),∀ z∈Icc (a-8*r) (b+8*r),
        |physicalKSGalileanVelocity φ hφ p epoch t z|≤M) →
      let H := fun t => physicalKSGalileanHeight φ hφ p epoch (s+t)
      let ρ := Real.sqrt (B*V^(2-κ/500)/h)*Real.sqrt T
      let δ := h*ρ
      let travel := (h+8*T)*ρ
      ∀ Z : ℤ→ℝ→ℝ,
        (∀ i : ℤ,o+i*step∈Icc L R → Z i 0=o+i*step ∧ AbsolutelyContinuousOnInterval (Z i) 0 T ∧
          (∀ t∈Icc 0 T,∀ u∈Icc 0 T, |Z i t-Z i u|≤M*|t-u|) ∧ actualFiniteMarkerVelocity H a b h T (Z i)) →
        ∀ i₀ : ℤ,o+i₀*step∈Icc L R → ∀ c D : ℝ,
        let z := Z i₀ T
        let shift := p*(s+T-epoch)
        let G := fun x => physicalKSHeight φ hφ (s+T) x-p*x
        c≤D → h*M+δ+travel<c →
        L≤z-D-h*M-δ-M*T → z+D+h*M+δ+M*T≤R →
        (∀ i : ℤ,o+i*step∈Icc L R → Z i T=z ∨ D+h*M+δ+travel< |Z i T-z|) →
        ∀ q∈({(z+c,z+D),(z-D,z-c)} : Set (ℝ×ℝ)),
        ∀ x∈Icc (q.1-h*M+shift) (q.2+h*M+shift),∀ y∈Icc (q.1-h*M+shift) (q.2+h*M+shift),
        ∀ v∈Icc (a+shift) (b+shift),∀ w∈Icc (a+shift) (b+shift),
        (∀ f∈Icc (a+shift) (b+shift),shallowForesightAction G h x v≤shallowForesightAction G h x f) →
        (∀ f∈Icc (a+shift) (b+shift),shallowForesightAction G h y w≤shallowForesightAction G h y f) →
        |(x-v)/h-(y-w)/h|≤max (step/T) ((q.2+h*M-(q.1-h*M))/(h+T))+6*ρ := by
  obtain ⟨B,hB,source⟩ := reverse_joint_local_physical_isolated_grid_on hk h1 hj
  refine ⟨B,hB,?_⟩
  filter_upwards [source,reverse_joint_local_short_foot_powers hk h1 hj] with V paid power
  intro r h M φ hφ p epoch s T a b L R o step Tp sp past LR low high cap H ρ δ travel
    Z grid
  have isolated := paid φ hφ p epoch s T a b L R o step Tp sp past LR low high cap Z grid
  intro i₀ _ c D z shift G cD gap lroom rroom iso q hq
  obtain ⟨V1,me,_,hp,_,_,_,_⟩ := power
  change M=V at me
  change 0<h at hp
  have mp : 0≤M := me ▸ zero_le_one.trans V1
  have rp : 0≤ρ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have sides := reverse_joint_local_isolated_sides (fun i => Z i T)
    (fun i : ℤ => o+i*step∈Icc L R) (mul_nonneg hp.le mp) (mul_nonneg hp.le rp)
    (mul_nonneg (show 0≤h+8*T by positivity) rp) cD gap lroom rroom iso q hq
  exact reverse_joint_local_lab_feet φ hφ p epoch (s+T) a b h _ _ _
    (isolated _ _ sides.1 sides.2.1 sides.2.2)

end KS.Stability



