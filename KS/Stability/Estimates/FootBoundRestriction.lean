import KS.Stability.Estimates.MaterialWindowOverlap

open Set
namespace KS.Stability

/-- A single actual chord cap on a whole window supplies every subwindow in
the Gronwall consumer, because clamping does not change fibers at a common time. -/
theorem foot_bound_restrict (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hsub : Icc c d ⊆ Icc a b)
    (h E : ℝ) (he : ∀ t ∈ Icc a b, ∀ x, ∀ y ∈ Icc
      (physicalKSLeftFoot φ hφ h hab (t,x)) (physicalKSRightFoot φ hφ h hab (t,x)),
      |physicalKSHeightLinearTerm φ hφ t y| ≤ E) :
    ∀ t ∈ Icc c d, ∀ x, ∀ y ∈ Icc
      (physicalKSLeftFoot φ hφ h hcd (t,x)) (physicalKSRightFoot φ hφ h hcd (t,x)),
      |physicalKSHeightLinearTerm φ hφ t y| ≤ E := by
  intro t ht x y hy
  apply he t (hsub ht) x y
  simpa only [physicalKSLeftFoot,physicalKSRightFoot,gapRayLength,gapRayRadii,positiveGapRay,
    clampedPhysicalKSHeightGap,projIcc_of_mem hab (hsub ht),projIcc_of_mem hcd ht] using hy

end KS.Stability
