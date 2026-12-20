import KS.Stability.Localization.InteractionLogInterior
import KS.Stability.Localization.InteractionParentBands
open Set MeasureTheory SchwartzMap
namespace KS.Stability
/-- Uniform D, K and all finite dyadic quartic bands, at a real
receiving center with logarithmic old collar. The output has no cap,
end-time, or frequency-count dependence. -/
theorem local_interaction_log_bands :
    ∃ C M : ℝ,1≤C ∧ 1≤M ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch x₀ r a b c B A : ℝ),
    a≤b → 1≤B → 1≤A → b-a≤B^(3/2:ℝ) → r^2*(2*B)^(3/4:ℝ)≤1 →
    (∀ t∈Icc a b,0<epoch+r^4*t) →
    let W := C*B*(1+Real.log (2+A+B))
    let u := physicalKSNormalizedVelocity φ hφ p epoch x₀ r
    let j := fun t x => deriv (deriv (u t)) x
    let d := fun z => ∫ t in a..b,∫ x in z-B..z+B,(j t x)^2
    let k := fun z => B⁻¹*(∫ t in a..b,∫ x in z-B..z+B,|u t x|^3)
    let J := fun ℓ => (∫ t in a..b,∫ x in c-B..c+B,(u t (x+ℓ)-u t x)^4)/Real.sqrt ℓ
    (∀ t∈Icc a b,∀ z,|z-c|≤W → (∫ x in z-B..z+B,(u t x)^2)≤1) →
    (∀ t∈Icc a b,∀ x,|x-c|≤W → |u t x|≤A ∧ |j t x|≤A) →
    d c≤M ∧ k c≤M ∧ ∀ (I : Finset ℤ) (bands : ℤ→Set ℝ),(∀ i,(bands i).Nonempty) →
    (∀ i∈I,∀ ℓ∈bands i,((Real.sqrt 2)^i)^2≤ℓ ∧ ℓ≤2*((Real.sqrt 2)^i)^2 ∧ 0<ℓ ∧ ℓ≤B/8) →
    Real.sqrt (∑ i∈I,sSup ((fun ℓ => (J ℓ)^2) '' bands i))≤M := by
  obtain ⟨C,M,c1,m1,mom⟩ := local_interaction_log_interior
  obtain ⟨G,g1,band⟩ := local_interaction_parent_bands
  let V := max M (G*(1+M+M))
  refine ⟨C+12,V,by linarith only [c1],m1.trans (le_max_left ..),?_⟩
  intro φ hφ p epoch x₀ r a b c B A ab b1 a1 hist anti pos W u j d k J mass cap
  have bp := zero_lt_one.trans_le b1
  let h := 1+Real.log (2+A+B)
  have lh : 1≤h := by dsimp only [h]; linarith only [Real.log_nonneg (by linarith only [a1,b1] : 1≤2+A+B)]
  have pad : C*B*h+11*B≤W := by
    change C*B*h+11*B≤(C+12)*B*h
    nlinarith only [mul_le_mul_of_nonneg_left lh bp.le,bp]
  have lift (z x : ℝ) (hz : |z-c|≤11*B) (hx : |x-z|≤C*B*h) : |x-c|≤W := by
    have H := abs_add_le (x-z) (z-c); rw [show x-z+(z-c)=x-c by ring] at H
    linarith only [H,pad,hz,hx]
  have m (z : ℝ) (hz : |z-c|≤11*B) : d z≤M ∧ k z≤M :=
    mom φ hφ p epoch x₀ r a b z B A ab b1 a1 hist anti pos
      (fun t ht x hx => mass t ht x (lift z x hz hx)) (fun t ht x hx => cap t ht x (lift z x hz hx))
  have mid := m c (by simp only [sub_self,abs_zero]; positivity)
  refine ⟨mid.1.trans (le_max_left ..),mid.2.trans (le_max_left ..),?_⟩
  intro I bands ne inside
  have old : 11*B≤W := by
    have nonneg : 0≤C*B*h := by have H := zero_le_one.trans c1; have H' := zero_le_one.trans lh; positivity
    linarith only [pad,nonneg]
  exact (band φ hφ p epoch x₀ r a b c B M M ab b1 hist anti (zero_le_one.trans m1) (zero_le_one.trans m1) pos I bands ne inside
    (fun t ht z hz => mass t ht z (hz.trans old)) (fun z hz => (m z hz).1)
    (fun z hz => (m z (by linarith only [hz,bp])).2)).trans (le_max_right ..)
end KS.Stability