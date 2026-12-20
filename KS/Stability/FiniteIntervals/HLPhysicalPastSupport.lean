import KS.Stability.FiniteIntervals.HLPhysicalDyadicSupport
import KS.Stability.PhysicalSpace.ActualFiniteShallowColumn
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability
/-- The terminal finite gap and the old physical amplitude supply all support
information on the past slice. Individual scale births remain inside this
old cylinder; only their central lower errors enter as analytic input. -/
theorem finite_HL_physical_shallow_dyadic :
    ∃ B C : ℝ, 1≤B ∧ 1≤C ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (p epoch a b u v x₀ h ρ : ℝ), a≤b → u≤v → 0<h → 0<ρ → ρ≤1 → 0<a-4*ρ^4 →
      let H := physicalKSGalileanHeight φ hφ p epoch
      let M := (ρ^3)⁻¹
      let K := B/ρ^4+B/ρ^6+M^2/2
      let Δ := H b x₀-twoFootEnvelopeIn (H b) h u v x₀
      x₀∈Ioo (u+4*h*M) (v-4*h*M) →
      (∀ t∈Icc (a-4*ρ^4) b,∀ z∈Icc (u-8*ρ) (v+8*ρ),
        |physicalKSGalileanVelocity φ hφ p epoch t z|≤M) →
      ∃ s : ℝ, |s|≤M ∧ ∀ t∈Icc a b,∀ x∈Icc u v,∀ (r : ℝ), 0<r →
        ∀ (n : ℕ) (E : ℕ → ℝ), (∀ i<n,0≤E i) →
        let F := H t
        let q := fun i : ℕ => (2:ℝ)^i*r
        let R := q n
        let D := Δ+2*K*(b-t)+2*M*|x-x₀|+(x-x₀)^2/(2*h)
        2*r≤R → x+R∈Icc u v → x+r-R∈Icc u v →
        (∀ i<n,∀ y∈({x+q i,x+r-q i} : Set ℝ), ∃ g e : ℝ, a≤g ∧ g<t ∧
          y∈Ioo (u+3*(t-g)/ρ^3+q i) (v-3*(t-g)/ρ^3-q i) ∧
          finiteProtectedHLValue (H g) u v (t-g) y-F y≤e ∧
          q i/(t-g)+2*(e+C*Real.sqrt (t-g)/ρ^4)/q i≤E i) →
        |(F (x+r)-F x)/r-(s-(x-x₀)/h)|≤2*(D/R+R/(2*h)+(∑ i∈Finset.range n,E i)/2) := by
  obtain ⟨B,hB,frozen⟩ := physicalKS_finite_shallow_support_of_protected_amplitude
  obtain ⟨C,hC,dyadic⟩ := finite_HL_physical_dyadic_support
  refine ⟨B,C,hB,hC,?_⟩
  intro φ hφ p epoch a b u v x₀ h ρ hab huv hh hρ hρ₁ hp H M K Δ hx₀ cap
  have square : ρ^2≤1 := by nlinarith only [mul_nonneg hρ.le (sub_nonneg.mpr hρ₁),hρ₁]
  obtain ⟨s,hs,S⟩ := frozen φ hφ p epoch hab huv hh hρ square hp hx₀ cap
  refine ⟨s,hs,?_⟩
  intro t ht x hx r hr n E hE F q R D large hasR hasL births
  obtain ⟨δ,hδ,δD,low,_⟩ := S t ht x hx
  change δ≤D at δD
  have point (z : ℝ) (hz : z∈Icc u v) :
      (s-(x-x₀)/h)*(z-x)-D-(z-x)^2/(2*h)≤F z-F x := by
    have T := low z hz
    change F x-δ+(s-(x-x₀)/h)*(z-x)-(z-x)^2/(2*h)≤F z at T
    linarith only [T,δD]
  apply dyadic φ hφ p epoch t u v x r h (s-(x-x₀)/h) D ρ hr hh (hδ.trans δD) hρ hρ₁ n E hE large
  · intro i hi y hy
    obtain ⟨g,e,ag,gt,inside,lower,price⟩ := births i hi y hy
    exact ⟨g,e,gt,by linarith only [ag,hp],fun τ hτ z hz =>
      cap τ ⟨by linarith only [ag,hτ.1],hτ.2.trans ht.2⟩ z hz,inside,lower,price⟩
  · simpa only [add_sub_cancel_left] using point (x+R) hasR
  · simpa only [show x+r-R-x=r-R by ring] using point (x+r-R) hasL
end KS.Stability
