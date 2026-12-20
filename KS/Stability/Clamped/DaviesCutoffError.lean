import KS.Stability.PhysicalSpace.LinearizedHeightCutoffErrorWindow

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal
namespace KS.Stability

/-- Bounded receiver weights preserve the actual O(1/R) error of the
outer spatial cutoff on the same regularized solution. -/
theorem davies_cutoff_error (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (p : H1) (P : C(TimeInterval T,H1))
    (hP : IsPhysicalLinearizedHeight φ hφ s T p P) (ρ : Schwartz)
    (hc : HasCompactSupport (ρ : ℝ → ℂ)) (hr : ∀ x, (ρ x).im = 0)
    (u v : TimeInterval T) (huv : (u : ℝ) ≤ v) :
    let a := (s : ℝ)+(u : ℝ)
    let c := (s : ℝ)+(v : ℝ)
    let μ := (volume.restrict (Ioc a c)).prod (volume : Measure ℝ)
    let τ := fun t : ℝ => (s : ℝ)+(Set.projIcc 0 (T : ℝ) T.property (t-s) : ℝ)
    let tcoord := fun t : ℝ => (Set.projIcc a c (add_le_add_right huv _) t : ℝ)
    let V := linearizedHeightRegularizedValue φ hφ s T p P (centeredLinearizedHeightKernel ρ)
    let U := physicalKSHeightSlope φ hφ
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (R : ℝ), 1 ≤ R → ∀ w : ℝ → ℝ, Measurable w → (∀ x, |w x| ≤ 1) →
      let χ := physicalLinearizedHeightCutoff R
      let F := fun z : ℝ × ℝ => χ z.2*V (τ z.1) z.2 *
        linearizedHeightCutoffSource χ (V (τ z.1)) (U (tcoord z.1)) z.2
      Integrable (fun z => w z.2*F z) μ ∧ ∫ z, |w z.2*F z| ∂μ ≤ B/R := by
  intro a c μ τ tcoord V U
  obtain ⟨B,hB,H⟩ := hP.regularized_cutoff_error_window φ hφ s T hs p P ρ hc hr u v huv
    (θ := 0) (h := 1) zero_lt_one
  refine ⟨B,hB,?_⟩
  intro R hR w hw h₁ χ F
  have H' := H R hR
  simp only [physicalKSHeightWeight,zero_div,zero_mul,mul_zero,Real.exp_zero,one_mul] at H'
  change Integrable F μ ∧ (∫ z, |F z| ∂μ) ≤ B/R at H'
  have he (z : ℝ × ℝ) : |w z.2*F z| ≤ |F z| := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_right (h₁ z.2) (abs_nonneg (F z))
  have hi : Integrable (fun z : ℝ × ℝ => w z.2*F z) μ := H'.1.norm.mono'
    ((hw.comp measurable_snd).aestronglyMeasurable.mul H'.1.aestronglyMeasurable) (.of_forall he)
  exact ⟨hi,(integral_mono hi.abs H'.1.abs he).trans H'.2⟩

end KS.Stability