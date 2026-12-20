import KS.Stability.PhysicalSpace.FlankParameters
import KS.Stability.PhysicalSpace.LinearizedHeightConvolutionGenerator

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology Convolution

namespace KS.Stability

set_option maxHeartbeats 1300000 in
/-- The spatial derivatives of the same physical flank sample fall on
the actual centered kernel. No spatial derivative of U is required. -/
theorem physicalKSFlankSample_spatial_jets (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (ρ : Schwartz)
    (hc : HasCompactSupport (ρ : ℝ → ℂ)) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    let V := fun x => physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel ρ x) t
    ContDiff ℝ (⊤ : ℕ∞) V ∧
      iteratedDeriv n V =
        fun x => physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel (schwartzDerivative n ρ) x) t := by
  dsimp only
  let U := physicalKSHeightSlope φ hφ t
  let f := fun x => (U x : ℂ)
  let u := h1D1 (globalHeightTimeExtend φ hφ t)
  let M := ContinuousLinearMap.mul ℝ ℂ
  have hcU : Continuous U := by
    have H := (globalHeightRepresentativeTime_spatial_and_timePDE φ hφ t ht).1
    have H' : ContDiff ℝ 3 (deriv (fun x => globalHeightRepresentativeTime φ hφ t x)) := H.deriv'
    change Continuous (fun x => 2*(iteratedDeriv 1 (fun y => globalHeightRepresentativeTime φ hφ t y) x).re)
    simp only [iteratedDeriv_one]
    exact continuous_const.mul (Complex.continuous_re.comp H'.continuous)
  have hf : LocallyIntegrable f volume := (Complex.continuous_ofReal.comp hcU).locallyIntegrable
  have hi (κ : Schwartz) (x : ℝ) : Integrable (fun y => f y*κ (x-y)) volume := by
    have H := integrable_schwartz_mul_L2 (centeredLinearizedHeightKernel κ x) u
    apply (H.const_mul (2 : ℂ)).congr
    filter_upwards [physicalKSHeightSlope_eq_twice_global_ae φ hφ ht] with y hy
    change U y = 2*(u y).re ∧ (u y).im = 0 at hy
    have hu : f y = 2*u y := by
      apply Complex.ext
      · simp [f,hy.1,Complex.mul_re]
      · simp [f,hy.2,Complex.mul_im]
    rw [centeredLinearizedHeightKernel_apply,hu]
    ring
  have he (κ : Schwartz) :
      (fun x => physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel κ x) t) =
        fun x => ((f ⋆[M,volume] (κ : ℝ → ℂ)) x).re := by
    funext x
    change (∫ y, (centeredLinearizedHeightKernel κ x y).re*U y) = (∫ y, f y*κ (x-y)).re
    have hRe : (∫ y, (f y*κ (x-y)).re) = (∫ y, f y*κ (x-y)).re := integral_re (hi κ x)
    rw [← hRe]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    change (centeredLinearizedHeightKernel κ x y).re*U y = (f y*κ (x-y)).re
    rw [centeredLinearizedHeightKernel_apply]
    simp [f,Complex.mul_re,mul_comm]
  have hC : ContDiff ℝ (⊤ : ℕ∞) (f ⋆[M,volume] (ρ : ℝ → ℂ)) :=
    hc.contDiff_convolution_right M hf (ρ.smooth ⊤)
  rw [he ρ,he (schwartzDerivative n ρ)]
  refine ⟨Complex.reCLM.contDiff.comp hC,?_⟩
  rw [iteratedDeriv_real_part _ hC,iteratedDeriv_compact_convolution_right _ _ hf (ρ.smooth ⊤) hc,
    schwartzDerivative_coe]

/-- At fixed x the centered test has the true temporal KS derivative;
reflection changes only the sign in the once-differentiated kernel. -/
theorem physicalKSFlankSample_centered_time_deriv (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (ρ : Schwartz) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    let U := physicalKSHeightSlope φ hφ t
    HasDerivAt (physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel ρ x))
      ((∫ y, (-(iteratedDeriv 4 (ρ : ℝ → ℂ) (x-y))-iteratedDeriv 2 (ρ : ℝ → ℂ) (x-y)).re*U y) -
        (∫ y, (deriv (ρ : ℝ → ℂ) (x-y)).re*(U y)^2)/2) t := by
  dsimp only
  have h := hasDerivAt_physicalKSHeightSlope_test φ hφ (centeredLinearizedHeightKernel ρ x) ht
  change HasDerivAt (physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel ρ x)) _ t at h
  simp_rw [schwartzLinear_centeredLinearizedHeightKernel_apply] at h
  have hd (y : ℝ) : (SchwartzMap.derivCLM ℂ ℂ (centeredLinearizedHeightKernel ρ x)) y =
      -deriv (ρ : ℝ → ℂ) (x-y) := by
    rw [SchwartzMap.derivCLM_apply, funext (centeredLinearizedHeightKernel_apply ρ x)]
    have H : HasDerivAt (fun z : ℝ => x-z) (-1) y := by
      simpa only [id_eq] using (hasDerivAt_id y).const_sub x
    have hD := (((ρ.smooth 1).differentiable (by norm_num) (x-y)).hasDerivAt.scomp y H).deriv
    change deriv (fun z : ℝ => ρ (x-z)) y = (-1 : ℝ) • deriv (ρ : ℝ → ℂ) (x-y) at hD
    simpa only [neg_smul,one_smul] using hD
  simp_rw [hd,Complex.neg_re,neg_mul,integral_neg] at h
  exact h.congr_deriv (by ring)


end KS.Stability