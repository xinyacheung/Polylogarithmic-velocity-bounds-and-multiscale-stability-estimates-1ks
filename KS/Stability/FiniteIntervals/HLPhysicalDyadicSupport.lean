import KS.Stability.FiniteIntervals.HLAdjacentSupported
import KS.Stability.FiniteIntervals.HLPhysicalAllAges
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability
/-- Each physical triple has one common birth surface on the given finite
interval. Births and central lower errors may depend on the center and scale. -/
theorem finite_HL_physical_dyadic_support :
    ∃ C : ℝ, 1≤C ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (p epoch b u v x r h slope D ρ : ℝ), 0<r → 0<h → 0≤D → 0<ρ → ρ≤1 →
      ∀ (n : ℕ) (E : ℕ → ℝ), (∀ i<n,0≤E i) →
      let H := physicalKSGalileanHeight φ hφ p epoch
      let F := H b
      let q := fun i : ℕ => (2:ℝ)^i*r
      let R := q n
      2*r≤R →
      (∀ i<n,∀ y∈({x+q i,x+r-q i} : Set ℝ), ∃ a e : ℝ, a<b ∧ 0<a-4*ρ^4 ∧
        (∀ t∈Icc (a-4*ρ^4) b,∀ z∈Icc (u-8*ρ) (v+8*ρ),
          |physicalKSGalileanVelocity φ hφ p epoch t z|≤(ρ^3)⁻¹) ∧
        y∈Ioo (u+3*(b-a)/ρ^3+q i) (v-3*(b-a)/ρ^3-q i) ∧
        finiteProtectedHLValue (H a) u v (b-a) y-F y≤e ∧
        q i/(b-a)+2*(e+C*Real.sqrt (b-a)/ρ^4)/q i≤E i) →
      slope*R-D-R^2/(2*h)≤F (x+R)-F x →
      slope*(r-R)-D-(r-R)^2/(2*h)≤F (x+r-R)-F x →
      |(F (x+r)-F x)/r-slope|≤2*(D/R+R/(2*h)+(∑ i∈Finset.range n,E i)/2) := by
  obtain ⟨C,hC,cmp⟩ := finite_HL_physical_all_age_adjacent
  refine ⟨C,hC,?_⟩
  intro φ hφ p epoch b u v x r h slope D ρ hr hh hD hρ hρ₁ n E hE H F q R large births supp leftsupp
  have jump (i : ℕ) (hi : i<n) (y : ℝ) (hy : y∈({x+q i,x+r-q i} : Set ℝ)) :
      (F (y+q i)-F y)/q i-(F y-F (y-q i))/q i≤E i := by
    obtain ⟨a,e,hab,past,cap,inside,lower,price⟩ := births i hi y hy
    exact (cmp φ hφ p epoch a b u v y ρ (q i) e hab hρ hρ₁ past
      (by dsimp [q]; positivity) cap inside lower).trans price
  apply finite_HL_adjacent_supported F x r h slope D hr hh hD n E hE large _ _ supp leftsupp
  · intro i hi
    have j := jump i hi (x+q i) (by simp)
    rwa [show x+q i+q i=x+2*q i by ring,add_sub_cancel_right] at j
  · intro i hi
    have j := jump i hi (x+r-q i) (by simp)
    rwa [sub_add_cancel,show x+r-q i-q i=x+r-2*q i by ring] at j
end KS.Stability
