import KS.Stability.FiniteIntervals.HLFirstUnitProtectedJets
import KS.Stability.FiniteIntervals.HLFirstUnitRectangle
open Set SchwartzMap
namespace KS.Stability
/-- Fixed old protected region supplies both seed jets throughout the entire
receiving slab. Its center is aligned at the terminal target. -/
theorem finite_HL_first_unit_protected_slab :
    ∃ A : ℝ, 1≤A ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (p q epoch a b u v x₀ target r rs D S : ℝ),
      0<rs → rs≤r → r^2≤1 → 0<a-4*r^4 → 0≤D →
      let M := (r^3)⁻¹
      let X := x₀-q*(target-epoch)
      let reach := rs*S+M*(rs^4*D)
      let U := physicalKSNormalizedVelocity φ hφ (p+q) target (X+(p+q)*(target-epoch)) rs
      |q|≤M → (∀ s∈Icc (a-4*r^4) b,∀ z∈Icc (u-8*r) (v+8*r),
        |physicalKSGalileanVelocity φ hφ p epoch s z|≤M) →
      a≤target-rs^4*D → target≤b → u≤x₀-reach → x₀+reach≤v →
      ∀ t∈Icc (-D) 0,∀ y∈Icc (-S) S, |U t y|≤A ∧ |iteratedDeriv 2 (U t) y|≤A := by
  obtain ⟨A,hA,jet⟩ := finite_HL_first_unit_protected_jets
  refine ⟨A,hA,?_⟩
  intro φ hφ p q epoch a b u v x₀ target r rs D S sp sr hr₁ past hD M X reach U hq old tlo thi left right t ht y hy
  let Z := target+rs^4*t
  let c := X+rs*y+q*(Z-epoch)
  have ⟨hs,hc⟩ := finite_HL_first_unit_reach sp ht hy q epoch target X 0
  simp only [mul_zero,sub_zero] at hs hc
  change Z∈Icc (target-rs^4*D) target at hs
  change |c-(X+q*(target-epoch))|≤rs*S+|q| *(rs^4*D) at hc
  rw [show X+q*(target-epoch)=x₀ by dsimp [X]; ring] at hc
  apply jet φ hφ p q epoch a b u v target X r rs t y sp sr hr₁ past hq old
  · exact ⟨tlo.trans hs.1,hs.2.trans thi⟩
  · have h : |c-x₀|≤reach := hc.trans (add_le_add_right (mul_le_mul_of_nonneg_right hq (mul_nonneg (pow_nonneg sp.le _) hD)) _)
    change c∈Icc u v
    exact ⟨by linarith only [(abs_le.mp h).1,left],by linarith only [(abs_le.mp h).2,right]⟩
end KS.Stability
