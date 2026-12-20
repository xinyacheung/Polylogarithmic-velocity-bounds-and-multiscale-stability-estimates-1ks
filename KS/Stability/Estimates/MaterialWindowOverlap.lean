import KS.Stability.Estimates.GapWeakMaterial

open Set

namespace KS.Stability

/-- At a common physical time the coefficients used by the two energy formulas agree. -/
theorem material_window_overlap (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    {a b c d t : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (ht : t ∈ Icc a b) (ht' : t ∈ Icc c d) (h x : ℝ) :
    physicalKSFootError φ hφ h hab (t, x) = physicalKSFootError φ hφ h hcd (t, x) ∧
    physicalKSFootGeometry φ hφ h hab (t, x) = physicalKSFootGeometry φ hφ h hcd (t, x) := by
  simp [physicalKSFootError, physicalKSFootGeometry, physicalKSLeftFoot, physicalKSRightFoot,
    gapRayLength, gapRayRadii, positiveGapRay, clampedPhysicalKSHeightGap,
    projIcc_of_mem hab ht, projIcc_of_mem hcd ht']


end KS.Stability
