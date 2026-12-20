import KS.Stability.Estimates.ConservativeRectangle
import KS.Stability.PhysicalSpace.LinearizedHeightConvolutionDrift

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Convolution
namespace KS.Stability

/-- Identify the precise undifferentiated flux occurring in the cutoff energy,
including its sign, with the physical kernel commutator. -/
theorem slope_flux_error (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (t : TimeInterval T) (z : L2) (ρ : Schwartz)
    (hr : ∀ y, (ρ y).im = 0) (x : ℝ) :
    let U := physicalKSHeightSlope φ hφ ((s : ℝ)+t.val)
    conservative_convolution (fun y => (U y : ℂ)*z y) ρ x -
      U x * conservative_convolution z ρ x =
      -centeredLinearizedHeightDriftError ρ U (fun y => (z y).re) x := by
  intro U
  let ψ := centeredLinearizedHeightKernel ρ x
  let u := shiftedKSHeightSlope φ hφ s T t
  let g := productL1 u z + productL1 z u
  have hp : 0 < s + timeNNReal t := lt_of_lt_of_le hs (le_add_of_nonneg_right zero_le)
  have he := linearizedHeight_physical_source_ae φ hφ s T t hp z
  let A := fun y => (ρ (x-y)).re*(z y).re
  let B := fun y => (ρ (x-y)).re*(U y*(z y).re)
  have hA := real_centeredHeightSlope_eq_integral ρ x z hr
  have hV : conservative_convolution z ρ x = ∫ y, A y :=
    (L2_conservative_test z ρ x).symm.trans hA.2
  have hi : Integrable (fun y => ((U y : ℂ)*z y)*ρ (x-y)) := by
    apply (integrable_schwartz_mul_L1 ψ g).congr
    filter_upwards [he] with y hy
    rw [hy,centeredLinearizedHeightKernel_apply,mul_comm (ρ _)]
    rfl
  have hRe (y : ℝ) : (((U y : ℂ)*z y)*ρ (x-y)).re = B y := by
    simp [B,Complex.mul_re,hr]; ring
  have hB : Integrable B := (Complex.reCLM.integrable_comp hi).congr (.of_forall hRe)
  have hF : conservative_convolution (fun y => (U y : ℂ)*z y) ρ x = ∫ y, B y := by
    change (∫ y, ((U y : ℂ)*z y)*ρ (x-y)).re = _
    exact (integral_re hi).symm.trans (integral_congr_ae (.of_forall hRe))
  have hC : centeredLinearizedHeightDriftError ρ U (fun y => (z y).re) x =
      U x*(∫ y, A y)-∫ y, B y := by
    rw [← integral_const_mul,← integral_sub (hA.1.const_mul (U x)) hB]
    apply integral_congr_ae
    filter_upwards with y
    dsimp only [A,B]
    ring
  rw [hC,hF,hV]
  ring

end KS.Stability
