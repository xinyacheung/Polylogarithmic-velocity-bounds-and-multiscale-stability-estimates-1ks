import KS.Stability.FiniteIntervals.GalileanDeepPast

open Set

namespace KS.Stability

/-- Uniform height increments on the true finite Galilean rectangle.
Only the one- and three-jet bounds measured on the rectangle are used. -/
theorem physicalKS_galilean_height_rectangle_bounds (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (p s : ℝ)
    {a b u v M L₁ L₃ : ℝ} (ha : 0 < a)
    (hJets : ∀ t ∈ Icc a b, ∀ x ∈ Icc u v,
      |physicalKSGalileanVelocity φ hφ p s t x| ≤ M ∧
      |deriv (physicalKSHeightSlope φ hφ t) (x+p*(t-s))| ≤ L₁ ∧
      |iteratedDeriv 3 (physicalKSHeightSlope φ hφ t) (x+p*(t-s))| ≤ L₃) :
    let H := physicalKSGalileanHeight φ hφ p s
    (∀ t ∈ Icc a b, ∀ x ∈ Icc u v, ∀ y ∈ Icc u v, |H t x-H t y| ≤ M*|x-y|) ∧
      ∀ t ∈ Icc a b, ∀ σ ∈ Icc a b, ∀ x ∈ Icc u v,
        |H t x-H σ x| ≤ (L₁+L₃+M^2/2)*|t-σ| := by
  dsimp only
  let U := physicalKSGalileanVelocity φ hφ p s
  let K := L₁+L₃+M^2/2
  constructor
  · intro t ht x hx y hy
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (hasDerivAt_physicalKSGalileanHeight_space φ hφ p s t z
        (ha.trans_le ht.1)).hasDerivWithinAt)
      (fun z hz => by simpa only [Real.norm_eq_abs] using (hJets t ht z hz).1)
      (convex_Icc u v) hy hx
  · intro t ht σ hσ x hx
    have hHd (τ : ℝ) (hτ : τ ∈ Icc a b) := hasDerivAt_physicalKSGalileanHeight_time φ hφ p s
      (ha.trans_le hτ.1) x
    have hN (τ : ℝ) (hτ : τ ∈ Icc a b) :
        ‖physicalKSHeightLinearTerm φ hφ τ (x+p*(τ-s))-(U τ x)^2/2‖ ≤ K := by
      obtain ⟨hu,h₁',h₃'⟩ := hJets τ hτ x hx
      have hu₂ := pow_le_pow_left₀ (abs_nonneg _) hu 2
      rw [sq_abs] at hu₂
      rw [Real.norm_eq_abs,physicalKS_height_linear_term_velocity φ hφ (ha.trans_le hτ.1)]
      have h := abs_sub (-(deriv (physicalKSHeightSlope φ hφ τ) (x+p*(τ-s))))
        (iteratedDeriv 3 (physicalKSHeightSlope φ hφ τ) (x+p*(τ-s)))
      rw [abs_neg] at h
      apply (abs_sub _ _).trans
      rw [abs_of_nonneg (by positivity : 0 ≤ (U τ x)^2/2)]
      dsimp [K,U] at *
      linarith only [h,h₁',h₃',hu₂]
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ => (hHd τ hτ).hasDerivWithinAt) hN (convex_Icc a b)
      hσ ht
    simpa only [Real.norm_eq_abs] using h


end KS.Stability
