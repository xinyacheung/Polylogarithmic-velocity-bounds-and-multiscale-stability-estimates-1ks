import KS.Stability.PhysicalSpace.SlopePDE

open MeasureTheory Set SchwartzMap LineDeriv
open scoped NNReal ContDiff BoundedContinuousFunction

namespace KS.Stability

/-- Identify the five classical space jets with the representatives of
the same H² slope lifts on any positive closed past strip. -/
theorem physicalKS_natural_strip_representatives (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀)
    (a T : ℝ≥0) (ha : 0 < a) (haT : a ≤ T) :
    let Φ := globalHeightRestriction T (globalHeight φ₀ hφ)
    let u := heightSlopeTrajectory T Φ
    let U := mildH2TrajectoryFrom 0 a T ha (h1D1 φ₀) u
    let V := mildD2H2Trajectory 0 a T ha haT (h1D1 φ₀) u
    ∃ Z : C(Icc (a : ℝ) (T : ℝ),H2),
      (∀ s, h2ToL2 (Z s) = h2D1 (V s)) ∧ (∀ s, h2D1 (Z s) = h2D2 (V s)) ∧
        ∀ (s : Icc (a : ℝ) (T : ℝ)) (x : ℝ),
          let W := fun y => globalHeightRepresentativeTime φ₀ hφ s y
          iteratedDeriv 1 W x = h2Representative0 (U s) x ∧
          iteratedDeriv 2 W x = h2Representative1 (U s) x ∧
          iteratedDeriv 3 W x = h2Representative0 (V s) x ∧
          iteratedDeriv 4 W x = h2Representative1 (V s) x ∧
          iteratedDeriv 5 W x = h2Representative1 (Z s) x := by
  dsimp only
  let Φ := globalHeightRestriction T (globalHeight φ₀ hφ)
  let u := heightSlopeTrajectory T Φ
  let V := mildD2H2Trajectory 0 a T ha haT (h1D1 φ₀) u
  have hWP := globalHeight_schwartzIntegral φ₀ hφ T
  have hu := heightSlope_mild_of_schwartzIntegral T φ₀ Φ hWP
  obtain ⟨Z,hZ⟩ := exists_mildD3H2Trajectory 0 a T ha haT (h1D1 φ₀) u hu
  have hL (s : Icc (a : ℝ) (T : ℝ)) : h2ToL2 (Z s) = h2D1 (V s) := hZ s
  have hD (s : Icc (a : ℝ) (T : ℝ)) : h2D1 (Z s) = h2D2 (V s) := by
    apply l2_toDistribution_injective
    change (h2D1 (Z s) : 𝓢'(ℝ,ℂ)) = (h2D2 (V s) : 𝓢'(ℝ,ℂ))
    rw [h2D1_toDistribution,hL,h2D2_toDistribution_D1]
  refine ⟨Z,hL,hD,?_⟩
  intro s x
  let W := fun y => globalHeightRepresentativeTime φ₀ hφ s y
  have hs : W = (h1Representative (Φ (includeTimeIntervalFrom a T s)) : ℝ → ℂ) :=
    congrArg (fun f : ℝ →ᵇ ℂ => (f : ℝ → ℂ))
      (globalHeightRepresentativeTime_restriction_apply φ₀ hφ T (includeTimeIntervalFrom a T s))
  have J (y : ℝ) := (heightRepresentative_spatialDerivatives_on_tail a T ha haT φ₀ Φ hWP s).2 y
  have h4 : iteratedDeriv 4 W = (h2Representative1 (V s) : ℝ → ℂ) := by
    rw [hs]
    exact funext fun y => (J y).2.2.2
  have hEq : (h2Representative0 (Z s) : ℝ → ℂ) = h2Representative1 (V s) := by
    have H := h2Representative0_ae (Z s)
    rw [hL] at H
    exact Measure.eq_of_ae_eq (H.trans (h2Representative1_ae (V s)).symm)
      (h2Representative0 (Z s)).continuous (h2Representative1 (V s)).continuous
  have h5 : iteratedDeriv 5 W x = h2Representative1 (Z s) x := by
    change iteratedDeriv (4+1) W x = _
    rw [iteratedDeriv_succ,h4,←hEq]
    exact (hasDerivAt_h2Representative0 (Z s) x).deriv
  change iteratedDeriv 1 W x = _ ∧ iteratedDeriv 2 W x = _ ∧
    iteratedDeriv 3 W x = _ ∧ iteratedDeriv 4 W x = _ ∧ iteratedDeriv 5 W x = _
  rw [hs] at h5 ⊢
  exact ⟨(J x).1,(J x).2.1,(J x).2.2.1,(J x).2.2.2,h5⟩


end KS.Stability
