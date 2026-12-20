import KS.Stability.Estimates.NaturalQuarticConvolution
import KS.Fourier.L1Fourier
import KS.Fourier.BoundedMultiplier

open MeasureTheory
open scoped FourierTransform Convolution ENNReal

namespace KS.Stability

/-- Identify the bounded pointwise kernel output with W34's actual
L² realization on integrable bounded data. The physical L² carrier
is preserved by the same convolution. -/
theorem inverseFourier_convolution_matches_L2 (g f : ℝ → ℂ)
    (hg : Continuous g) (hgi : Integrable g) (hK : Integrable (𝓕⁻ g))
    (hgb : MemLp g ∞ volume) (hfi : Integrable f) (hf₂ : MemLp f 2 volume)
    (A : ℝ) (hA : 0 ≤ A) (hfa : ∀ x, ‖f x‖ ≤ A) :
    let K := 𝓕⁻ g
    let V := K ⋆[ContinuousLinearMap.mul ℂ ℂ] f
    ∃ hV : MemLp V 2 volume,
      boundedFourierMultiplier g hgb (hf₂.toLp f) = hV.toLp V ∧
        ∀ x, ‖V x‖ ≤ A*(∫ y, ‖K y‖) := by
  dsimp only
  let K := 𝓕⁻ g
  let V := K ⋆[ContinuousLinearMap.mul ℂ ℂ] f
  obtain ⟨hVi,hVF,hVb⟩ := inverseFourier_bounded_convolution g f hg hgi hK hfi A hA hfa
  have hV : MemLp V 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hVi.aestronglyMeasurable).mpr ?_
    let C := A*(∫ y, ‖K y‖)
    have hC : 0 ≤ C := mul_nonneg hA (integral_nonneg (fun _ => norm_nonneg _))
    apply (hVi.norm.const_mul C).mono'
    · exact (hVi.aestronglyMeasurable.norm.pow (2 : ℕ))
    · apply Filter.Eventually.of_forall
      intro x
      rw [Real.norm_of_nonneg (sq_nonneg ‖V x‖),pow_two]
      exact mul_le_mul_of_nonneg_right (hVb x) (norm_nonneg _)
  have hc {u : ℝ → ℂ} (hui : Integrable u) (hu : MemLp u 2 volume) :
      𝓕 u =ᵐ[volume] fourierL2 (hu.toLp u) := by
    have hu₁ := memLp_one_iff_integrable.mpr hui
    have hSame := hu₁.coeFn_toLp.trans hu.coeFn_toLp.symm
    have hcompat := coeFn_fourierL1_eq_fourierL2 (hu₁.toLp u) (hu.toLp u) hSame
    apply hcompat.mono
    intro x hx
    rw [← hx,fourierL1_apply]
    exact (Real.fourier_congr_ae hu₁.coeFn_toLp x).symm
  refine ⟨hV,?_ ,hVb⟩
  apply fourierL2.injective
  apply Lp.ext
  filter_upwards [coeFn_fourierL2_boundedFourierMultiplier g hgb (hf₂.toLp f),
    hc hVi hV,hc hfi hf₂] with x hx hVx hfx
  rw [hx,← hVx,← hfx]
  exact (congrFun hVF x).symm


end KS.Stability
