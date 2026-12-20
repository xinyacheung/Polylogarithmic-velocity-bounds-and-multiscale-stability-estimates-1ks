import KS.Stability.PhysicalSpace.LinearizedHeightRegularizedH1
import KS.Stability.Estimates.GapWeakRectangle

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal

namespace KS.Stability

/-- On a rectangle, glue an actual time-integrated density identity to
its spatially paired form. The only joint integrability needed here is
that of the pre-spatially-paired density. -/
theorem linearizedHeight_rectangle_trace_from_slices
    {a c l r : ℝ} (hac : a ≤ c) (hlr : l ≤ r)
    (F : ℝ × ℝ → ℝ) (G D : ℝ → ℝ)
    (hF : Integrable F ((volume.restrict (Ioc a c)).prod (volume.restrict (Ioc l r))))
    (hT : ∀ᵐ x : ℝ, (∫ t in a..c, F (t,x)) = D x)
    (hX : ∀ᵐ t : ℝ, t ∈ Ioo a c → (∫ x in l..r, F (t,x)) = G t) :
    (∫ t in a..c, G t) = ∫ x in l..r, D x := by
  have hc : ∀ᵐ t : ℝ, t ≠ c := by
    apply ae_iff.mpr
    classical
    simpa only [not_not, ofPred_eq_eq_singleton] using measure_singleton (μ := (volume : Measure ℝ)) c
  have hX' : (∫ t in a..c, ∫ x in l..r, F (t,x)) = ∫ t in a..c, G t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hX, hc] with t ht htne hti
    rw [uIoc_of_le hac] at hti
    exact ht ⟨hti.1, lt_of_le_of_ne hti.2 htne⟩
  have hT' : (∫ x in l..r, ∫ t in a..c, F (t,x)) = ∫ x in l..r, D x :=
    intervalIntegral.integral_congr_ae (hT.mono fun _ hx _ => hx)
  rw [← hX', ← hT']
  simp only [intervalIntegral.integral_of_le hac, intervalIntegral.integral_of_le hlr]
  exact integral_integral_swap hF

/-- The actual weighted time trace on the same spatially cut convolution.
The cutoff multiplies both occurrences of the primitive in the quadratic form. -/
theorem IsPhysicalLinearizedHeight.regularized_cutoff_time_trace
    (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0) (hs : 0 < s)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) (ρ : Schwartz) (χ : ℝ → ℝ)
    (a₀ c₀ : TimeInterval T) (hac₀ : (a₀ : ℝ) ≤ c₀)
    {h θ : ℝ} (hh : 0 < h) :
    let a := (s : ℝ) + (a₀ : ℝ)
    let c := (s : ℝ) + (c₀ : ℝ)
    let hac : a ≤ c := add_le_add (le_refl _) hac₀
    let b := physicalKSHeightWeight φ₀ hφ h θ
    let Δ := physicalKSHeightGap φ₀ hφ h
    let U := physicalKSHeightSlope φ₀ hφ
    let κ := centeredLinearizedHeightKernel ρ
    let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P κ
    let Y := fun t x => Real.exp (-b t x) * (χ x * V t x)
    let M := fun t x => (θ / 2) *
      (physicalKSHeightLinearTerm φ₀ hφ t x - physicalKSFootError φ₀ hφ h hac (t,x) +
        physicalKSFootGeometry φ₀ hφ h hac (t,x) + (deriv (Δ t) x)^2 / 2)
    let F := fun t x => (Real.exp (-b t x) * Y t x) *
      (χ x * (linearizedHeightWeakRHS φ₀ hφ s T P (κ x) (t-s)).re) +
      (U t x * deriv (b t) x - M t x) * (Y t x)^2
    ∀ᵐ x : ℝ, IntervalIntegrable (fun t => F t x) volume a c ∧
      (∫ t in a..c, F t x) = (Y c x)^2/2 - (Y a x)^2/2 := by
  dsimp only
  let a := (s : ℝ) + (a₀ : ℝ)
  let c := (s : ℝ) + (c₀ : ℝ)
  have hac : a ≤ c := add_le_add (le_refl _) hac₀
  let b := physicalKSHeightWeight φ₀ hφ h θ
  let Δ := physicalKSHeightGap φ₀ hφ h
  let U := physicalKSHeightSlope φ₀ hφ
  let κ := centeredLinearizedHeightKernel ρ
  let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P κ
  filter_upwards [hP.regularized_material_time_traces φ₀ hφ s T hs P₀ P κ a₀ c₀ hac₀
    (θ := θ) hh] with x hx
  let Y₀ := fun t => Real.exp (-b t x) * V t x
  let G := fun t => Real.exp (-b t x) * Y₀ t *
    (linearizedHeightWeakRHS φ₀ hφ s T P (κ x) (t-s)).re +
      (U t x * deriv (b t) x - (θ / 2) *
        (physicalKSHeightLinearTerm φ₀ hφ t x - physicalKSFootError φ₀ hφ h hac (t,x) +
          physicalKSFootGeometry φ₀ hφ h hac (t,x) + (deriv (Δ t) x)^2 / 2)) * (Y₀ t)^2
  have hleft : V a x = (schwartzTestL2 (κ x) (h1ToL2 (P a₀))).re :=
    hP.regularizedValue_at φ₀ hφ s T P₀ P κ a₀ x
  have hright : V c x = (schwartzTestL2 (κ x) (h1ToL2 (P c₀))).re :=
    hP.regularizedValue_at φ₀ hφ s T P₀ P κ c₀ x
  have hG : (∫ t in a..c, G t) = (Y₀ c)^2/2 - (Y₀ a)^2/2 := by
    dsimp only [Y₀]
    rw [hleft, hright]
    exact hx.2
  let Fx := fun t => (Real.exp (-b t x) * (Real.exp (-b t x) * (χ x * V t x))) *
    (χ x * (linearizedHeightWeakRHS φ₀ hφ s T P (κ x) (t-s)).re) +
      (U t x * deriv (b t) x - (θ / 2) *
        (physicalKSHeightLinearTerm φ₀ hφ t x - physicalKSFootError φ₀ hφ h hac (t,x) +
          physicalKSFootGeometry φ₀ hφ h hac (t,x) + (deriv (Δ t) x)^2 / 2)) *
        (Real.exp (-b t x) * (χ x * V t x))^2
  change IntervalIntegrable Fx volume a c ∧ _
  have he : Fx = fun t => (χ x)^2 * G t := by
    funext t
    dsimp only [Fx, G, Y₀]
    ring
  refine ⟨he.symm ▸ (show IntervalIntegrable G volume a c from hx.1).const_mul _, ?_⟩
  change (∫ t in a..c, Fx t) =
    (Real.exp (-b c x) * (χ x * V c x))^2/2 - (Real.exp (-b a x) * (χ x * V a x))^2/2
  rw [he, intervalIntegral.integral_const_mul, hG]
  dsimp only [Y₀]
  ring


end KS.Stability
