import KS.Stability.FiniteIntervals.HLProtectedLowerData
namespace KS.Stability
open Set SchwartzMap
/-- Fixed old protected jets supply both receiving cap bounds at every point
whose drifting old coordinates lie in the same original physical rectangle. -/
theorem finite_HL_reentry_protected_jets :
    ∃ A : ℝ, 1≤A ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (p q epoch a b u v target X r rs t y : ℝ),
      0<rs → 0<r → r^2≤1 → 0<a-4*r^4 → |q|≤(r^3)⁻¹ →
      (∀ s∈Icc (a-4*r^4) b,∀ z∈Icc (u-8*r) (v+8*r),
        |physicalKSGalileanVelocity φ hφ p epoch s z|≤(r^3)⁻¹) →
      let T := target+rs^4*t
      let Y := X+rs*y+q*(T-epoch)
      let H := X+(p+q)*(target-epoch)
      let U := physicalKSNormalizedVelocity φ hφ (p+q) target H rs
      T∈Icc a b → Y∈Icc u v → |U t y|≤A*(rs/r)^3 ∧ |iteratedDeriv 2 (U t) y|≤A*(rs/r)^5 := by
  obtain ⟨J,J₁,jet⟩ := physicalKS_galilean_rectangle_jets_of_protected_amplitude
  refine ⟨J+2,by linarith,?_⟩
  intro φ hφ p q epoch a b u v target X r rs t y sp rp hr₁ past drift old T Y H U ht hy
  have pos : 0<T := (past.trans_le (sub_le_self a (by positivity))).trans_le ht.1
  have whereAt : H+rs*y+(p+q)*(T-target)=Y+p*(T-epoch) := by dsimp [H,Y]; ring
  have cap := old T ⟨(sub_le_self a (by positivity)).trans ht.1,ht.2⟩ Y
    ⟨by linarith only [hy.1,rp],by linarith only [hy.2,rp]⟩
  have point : U t y=rs^3*(physicalKSGalileanVelocity φ hφ p epoch T Y-q) := by
    change rs^3*(physicalKSHeightSlope φ hφ T (H+rs*y+(p+q)*(T-target))-(p+q))=_
    rw [whereAt]; unfold physicalKSGalileanVelocity; ring
  constructor
  · rw [point,abs_mul,abs_of_pos (pow_pos sp _)]
    calc
      _ ≤ rs^3*((r^3)⁻¹+(r^3)⁻¹) := mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add cap drift)) (pow_nonneg sp.le _)
      _ = 2*(rs/r)^3 := by field_simp [rp.ne']; ring
      _ ≤ (J+2)*(rs/r)^3 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (div_nonneg sp.le rp.le) _)
  · have g := physicalKS_normalized_positive_jet_scaling φ hφ (p:=p+q) (x₀:=H) pos 2 (by decide) (by decide) y
    change iteratedDeriv 2 (U t) y=rs^5*iteratedDeriv 2 (physicalKSHeightSlope φ hφ T) (H+rs*y+(p+q)*(T-target)) at g
    rw [g,whereAt,abs_mul,abs_of_pos (pow_pos sp _)]
    have j := jet φ hφ p epoch rp hr₁ past old T ht Y hy 2 (by decide)
    calc
      _ ≤ rs^5*(J/r^5) := mul_le_mul_of_nonneg_left j (pow_nonneg sp.le _)
      _ = J*(rs/r)^5 := by field_simp [rp.ne']
      _ ≤ (J+2)*(rs/r)^5 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (div_nonneg sp.le rp.le) _)
end KS.Stability
