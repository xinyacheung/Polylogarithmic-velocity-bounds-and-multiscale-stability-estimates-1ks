import KS.Stability.PhysicalSpace.ShortQuarticSymbol
import KS.Stability.Estimates.NaturalQuarticConvolutionBoundedL2
import KS.Semigroup.H2LinearSmoothing

open MeasureTheory Filter
open scoped FourierTransform ENNReal NNReal

namespace KS.Stability

/-- Short-age amplitude bounds for the same three W34 L² linear
operators used by the physical Duhamel equation. The initial slope is
only in L² with a bounded representative. -/
theorem physical_short_evolution_amplitude :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : ℝ≥0) (hτ : 0 < τ), τ ≤ 1 →
      ∀ (f : ℝ → ℂ) (hf : MemLp f 2 volume) (A : ℝ), 0 ≤ A →
      (∀ x, ‖f x‖ ≤ A) →
      (∀ᵐ x ∂volume, ‖evolution 0 τ (hf.toLp f) x‖ ≤ C*A) ∧
      (∀ᵐ x ∂volume, ‖evolutionD1 0 τ hτ (hf.toLp f) x‖ ≤ C*A*(τ : ℝ)^(-(1/4) : ℝ)) ∧
      ∀ᵐ x ∂volume, ‖evolutionD2 0 τ hτ (hf.toLp f) x‖ ≤ C*A*(τ : ℝ)^(-(1/2) : ℝ) := by
  obtain ⟨C,hC,H⟩ := physical_quartic_short_kernel_L1
  refine ⟨C,hC,?_⟩
  intro τ hτ hτ₁ f hf A hA hfa
  let g := fun (j : ℕ) ξ => ((((2*Real.pi*ξ : ℝ) : ℂ)*Complex.I)^j * frequencyMultiplier 0 τ ξ)
  have Hg (j : ℕ) (hj : j ≤ 2) := physical_short_quartic_symbol_properties j hj τ hτ hτ₁
  let W := fun (j : ℕ) (hj : j ≤ 2) => boundedFourierMultiplier (g j) (Hg j hj).2.2
  have Hact (j : ℕ) (hj : j ≤ 2) : ∀ᵐ x ∂volume,
      ‖W j hj (hf.toLp f) x‖ ≤ C*A*(τ : ℝ)^(-(j : ℝ)/4) := by
    obtain ⟨L,hL⟩ := H j hj τ hτ hτ₁
    have H0 := boundedFourierMultiplier_kernel_amplitude (g j) f (Hg j hj).1
      (Hg j hj).2.1 L (Hg j hj).2.2 hf A hA hfa
    filter_upwards [H0] with x hx
    exact hx.trans ((mul_le_mul_of_nonneg_left hL hA).trans_eq (by ring))
  have eq₀ : W 0 (by decide) (hf.toLp f) = evolution 0 τ (hf.toLp f) := by
    apply fourierL2.injective
    apply Lp.ext
    filter_upwards [coeFn_fourierL2_boundedFourierMultiplier (g 0) (Hg 0 (by decide)).2.2 (hf.toLp f),
      coeFn_fourierL2_evolution 0 τ (hf.toLp f)] with ξ hx hy
    rw [hx,hy]
    simp only [g,pow_zero,one_mul]
  have eq₁ : W 1 (by decide) (hf.toLp f) = evolutionD1 0 τ hτ (hf.toLp f) := by
    apply fourierL2.injective
    apply Lp.ext
    filter_upwards [coeFn_fourierL2_boundedFourierMultiplier (g 1) (Hg 1 (by decide)).2.2 (hf.toLp f),
      coeFn_fourierL2_evolutionD1 0 τ hτ (hf.toLp f)] with ξ hx hy
    rw [hx,hy]
    simp only [g,pow_one,derivativeFrequencyMultiplier]
  have eq₂ : W 2 (by decide) (hf.toLp f) = evolutionD2 0 τ hτ (hf.toLp f) := by
    apply fourierL2.injective
    apply Lp.ext
    filter_upwards [coeFn_fourierL2_boundedFourierMultiplier (g 2) (Hg 2 (by decide)).2.2 (hf.toLp f),
      coeFn_fourierL2_evolutionD2 0 τ hτ (hf.toLp f)] with ξ hx hy
    rw [hx,hy]
    simp only [g,secondFrequencyMultiplier_eq_derivative,derivativeFrequencyMultiplier]
    push_cast
    ring
  refine ⟨?_,?_,?_⟩
  · have H0 := Hact 0 (by decide)
    rw [eq₀] at H0
    simpa only [Nat.cast_zero,neg_zero,zero_div,Real.rpow_zero,mul_one] using H0
  · have H1 := Hact 1 (by decide)
    rw [eq₁] at H1
    simpa only [Nat.cast_one,neg_div] using H1
  · have H2 := Hact 2 (by decide)
    rw [eq₂] at H2
    have e : -(↑(2 : ℕ) : ℝ)/4 = -(1/2) := by norm_num
    rwa [e] at H2



end KS.Stability
