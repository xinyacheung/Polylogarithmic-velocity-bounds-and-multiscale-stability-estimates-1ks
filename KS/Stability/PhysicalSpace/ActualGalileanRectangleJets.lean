import KS.Stability.PhysicalSpace.ActualPhysicalLocalJets

open Set

namespace KS.Stability

/-- All four physical jets on the inner rectangle use the same
Galilean background and the same amplitude on its expanded true past. -/
theorem physicalKS_galilean_rectangle_jets_of_protected_amplitude :
    ∃ B ≥ 1, ∀ (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (p s : ℝ)
      {a b u v r : ℝ}, 0 < r → r^2 ≤ 1 → 0 < a-4*r^4 →
      (∀ t ∈ Icc (a-4*r^4) b, ∀ x ∈ Icc (u-8*r) (v+8*r),
        |physicalKSGalileanVelocity φ hφ p s t x| ≤ (r^3)⁻¹) →
      ∀ t ∈ Icc a b, ∀ x ∈ Icc u v, ∀ j ∈ Icc (1 : ℕ) 4,
        |iteratedDeriv j (physicalKSHeightSlope φ hφ t) (x+p*(t-s))| ≤ B/r^(j+3) := by
  obtain ⟨B,hB,HB⟩ := physicalKS_four_local_jets_galilean_past
  refine ⟨B,hB,?_⟩
  intro φ hφ p s a b u v r hr hr₁ htime hAmp t ht x hx j hj
  have htime' : 0 < t-4*r^4 := htime.trans_le (sub_le_sub_right ht.1 _)
  have hScope (τ : ℝ) (hτ : τ ∈ Icc (-4 : ℝ) 0) (z : ℝ) (hz : z ∈ Icc (-8 : ℝ) 8) :
      r^3*|physicalKSHeightSlope φ hφ (t+r^4*τ) ((x+p*(t-s))+r*z+p*(r^4*τ))-p| ≤ 1 := by
    have ht' : t+r^4*τ ∈ Icc (a-4*r^4) b := ⟨by
      nlinarith only [ht.1,mul_le_mul_of_nonneg_left hτ.1 (pow_nonneg hr.le 4)],
      by nlinarith only [ht.2,mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hr.le 4) hτ.2]⟩
    have hx' : x+r*z ∈ Icc (u-8*r) (v+8*r) := ⟨by
      nlinarith only [hx.1,mul_le_mul_of_nonneg_left hz.1 hr.le],
      by nlinarith only [hx.2,mul_le_mul_of_nonneg_left hz.2 hr.le]⟩
    have H := hAmp _ ht' _ hx'
    unfold physicalKSGalileanVelocity at H
    rw [show (x+p*(t-s))+r*z+p*(r^4*τ) = (x+r*z)+p*((t+r^4*τ)-s) by ring]
    have I := mul_le_mul_of_nonneg_left H (pow_nonneg hr.le 3)
    exact I.trans_eq (mul_inv_cancel₀ (by positivity : 0 < r^3).ne')
  have H := HB φ hφ p t (x+p*(t-s)) r hr hr₁ htime' hScope
  exact H j hj


end KS.Stability
