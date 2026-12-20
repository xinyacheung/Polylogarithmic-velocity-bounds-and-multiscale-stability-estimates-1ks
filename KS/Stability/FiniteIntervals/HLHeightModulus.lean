import KS.Stability.FiniteIntervals.HLContactMass
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- The contact-square modulus of the actual height from the HJ equation
on that square. Neither velocity nor pressure is sampled outside it. -/
theorem finite_HL_height_modulus (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p s x₀ r L a b l h M E : ℝ} (hL : 0<L) (_hM : 0≤M) (_hE : 0≤E)
    (ht : ∀ t∈Icc a b,0<s+r^4*(L*t)) :
    let F := finiteProtectedHLSlowHeight φ hφ p s x₀ r L
    let U := finiteProtectedHLSlowVelocity φ hφ p s x₀ r L
    (∀ t∈Icc a b,∀ z∈Icc l h, |U t z|≤M ∧
        |-(L^3)⁻¹*iteratedDeriv 3 (U t) z-(r^2/L)*deriv (U t) z|≤E) →
    ∀ t∈Icc a b,∀ τ∈Icc a b,∀ y∈Icc l h,∀ z∈Icc l h,
      |F τ z-F t y|≤(M^2/2+E)*|τ-t|+M*|z-y| := by
  intro F U cap t h₁ τ h₂ y hy z hz
  have space : |F t z-F t y|≤M*|z-y| := by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w _ => (hasDerivAt_finiteProtectedHLSlowHeight_space φ hφ
        (p:=p) (x₀:=x₀) hL (ht t h₁) w).hasDerivWithinAt)
      (fun w hw => by simpa only [Real.norm_eq_abs] using (cap t h₁ w hw).1)
      (convex_Icc l h) hy hz
  have time : |F τ z-F t z|≤(M^2/2+E)*|τ-t| := by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw => (hasDerivAt_finiteProtectedHLSlowHeight_time φ hφ
        (p:=p) (x₀:=x₀) hL (ht w hw) z).hasDerivWithinAt)
      (fun w hw => by
        obtain ⟨A,B⟩ := cap w hw z hz
        have S : (U w z)^2 ≤ M^2 := by
          nlinarith only [sq_abs (U w z),mul_self_le_mul_self (abs_nonneg _) A]
        change |-(U w z)^2/2-(L^3)⁻¹*iteratedDeriv 3 (U w) z-(r^2/L)*deriv (U w) z| ≤ _
        exact abs_le.mpr ⟨by linarith only [(abs_le.mp B).1,S],
          by linarith only [(abs_le.mp B).2,sq_nonneg (U w z),sq_nonneg M]⟩)
      (convex_Icc a b) h₁ h₂
  calc |F τ z-F t y| = |(F τ z-F t z)+(F t z-F t y)| := by congr 1; ring
       _ ≤ _ := (abs_add_le ..).trans (add_le_add time space)

end KS.Stability
