import KS.Stability.PhysicalSpace.LinearizedHeightKernelL2
import KS.Stability.PhysicalSpace.LinearizedHeightConvolutionGenerator

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Convolution

namespace KS.Stability

private theorem iteratedDeriv_imaginary_part (f : ℝ → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (n : ℕ) :
    iteratedDeriv n (fun x => (f x).im) = fun x => (iteratedDeriv n f x).im := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hd : deriv (fun x => (f x).im) = fun x => (deriv f x).im := by
      funext x
      exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x
        (hf.differentiable (by simp) x).hasDerivAt).deriv
    rw [hd]
    exact ih (deriv f) hf.deriv'

/-- At fixed smoothing scale all spatial jets of the actual tested
trajectory have square integrals bounded by the initial slot's current L² norm.
The constant is a kernel constant, with no division by the elapsed time. -/
theorem IsPhysicalLinearizedHeight.regularized_jet_sq_integral
    (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) (ρ : Schwartz)
    (hcρ : HasCompactSupport (ρ : ℝ → ℂ)) (hρ : ∀ x, (ρ x).im = 0) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : TimeInterval T,
      let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P
        (centeredLinearizedHeightKernel ρ) ((s : ℝ) + t)
      Integrable (fun x => (iteratedDeriv n V x)^2) volume ∧
        (∫ x, (iteratedDeriv n V x)^2) ≤ B * ‖h1ToL2 (P t)‖^2 := by
  let D := schwartzDerivative n ρ
  let k := fun y => (D y).re
  have hcD : HasCompactSupport (D : ℝ → ℂ) := by
    change HasCompactSupport (fun y => D y)
    simp_rw [D, schwartzDerivative_coe]
    induction n with
    | zero => exact hcρ
    | succ n ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv
  have hK := (hcD.isCompact).isBounded
  obtain ⟨R, hR⟩ := hK.subset_closedBall (0 : ℝ)
  let r := max R 0 + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hRr : R < r := by dsimp [r]; linarith [le_max_left R 0]
  have hks (y : ℝ) (hy : y ∉ Ioc (-r) r) : k y = 0 := by
    have hny : y ∉ tsupport (D : ℝ → ℂ) := by
      intro hmem
      have hh := hR hmem
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hh
      exact hy ⟨by linarith [(abs_le.mp hh).1], by linarith [(abs_le.mp hh).2]⟩
    have hh := image_eq_zero_of_notMem_tsupport hny
    change (D y).re = 0
    rw [hh, Complex.zero_re]
  let β := (SchwartzMap.seminorm ℝ 0 0) D
  have hβ : 0 ≤ β := apply_nonneg _ _
  have hkB (y : ℝ) : |k y| ≤ β :=
    (Complex.abs_re_le_norm _).trans (SchwartzMap.norm_le_seminorm ℝ D y)
  refine ⟨(2*r*β)^2, sq_nonneg _, fun t => ?_⟩
  let f := h1Representative (P t)
  let J := h1ToL2 (P t)
  let L := ContinuousLinearMap.mul ℝ ℂ
  have hfl : LocallyIntegrable (f : ℝ → ℂ) volume := f.continuous.locallyIntegrable
  have hf₂ : Integrable (fun x => ‖f x‖^2) volume := by
    refine ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable J)).mp (Lp.memLp J)).congr ?_
    filter_upwards [h1Representative_ae (P t)] with x hx
    dsimp only [J, f] at hx ⊢
    rw [hx]
  have hreal (x : ℝ) : (f x).re^2 ≤ ‖f x‖^2 := by
    rw [← sq_abs ((f x).re)]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  have hf₂re : Integrable (fun x => (f x).re^2) volume :=
    hf₂.mono' ((Complex.continuous_re.comp f.continuous).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hreal x)
  have hn : (∫ x, (f x).re^2) ≤ ‖J‖^2 := by
    rw [l2_norm_sq_eq_integral]
    apply (integral_mono hf₂re hf₂ hreal).trans_eq
    apply integral_congr_ae
    filter_upwards [h1Representative_ae (P t)] with x hx
    dsimp only [J,f]
    rw [hx]
  have hjet :
      iteratedDeriv n (linearizedHeightRegularizedValue φ₀ hφ s T P₀ P
        (centeredLinearizedHeightKernel ρ) ((s : ℝ) + t)) =
        fun x => ∫ y, k (x-y) * (f y).re := by
    have hh := congrArg (iteratedDeriv n) (hP.regularizedValue_eq_convolution φ₀ hφ s T P₀ P ρ t)
    refine hh.trans ?_
    have hc : ContDiff ℝ (⊤ : ℕ∞) ((f : ℝ → ℂ) ⋆[L, volume] (ρ : ℝ → ℂ)) :=
      hcρ.contDiff_convolution_right L hfl (ρ.smooth ⊤)
    rw [iteratedDeriv_real_part _ hc, iteratedDeriv_compact_convolution_right _ _ hfl (ρ.smooth ⊤) hcρ]
    funext x
    have he (y : ℝ) : (centeredLinearizedHeightKernel D x) y =
        iteratedDeriv n (ρ : ℝ → ℂ) (x-y) := by
      rw [centeredLinearizedHeightKernel_apply]
      exact congrFun (schwartzDerivative_coe n ρ) (x-y)
    have hi : Integrable (fun y => f y * iteratedDeriv n (ρ : ℝ → ℂ) (x-y)) volume := by
      refine (integrable_schwartz_mul_L2 (centeredLinearizedHeightKernel D x) J).congr ?_
      filter_upwards [h1Representative_ae (P t)] with y hy
      dsimp only [J,f]
      rw [he, hy, mul_comm]
    change (∫ y, f y * iteratedDeriv n (ρ : ℝ → ℂ) (x-y)).re = _
    refine (integral_re hi).symm.trans ?_
    apply integral_congr_ae
    filter_upwards with y
    have hDre : (iteratedDeriv n (ρ : ℝ → ℂ) (x-y)).re = k (x-y) :=
      congrArg Complex.re ((he y).symm.trans (centeredLinearizedHeightKernel_apply D x y))
    have hDim : (iteratedDeriv n (ρ : ℝ → ℂ) (x-y)).im = 0 := by
      have him := iteratedDeriv_imaginary_part (ρ : ℝ → ℂ) (ρ.smooth ⊤) n
      rw [← congrFun him (x-y), show (fun v => (ρ v).im) = fun _ => 0 from funext hρ,
        iteratedDeriv_const]
      split <;> rfl
    change (f y * iteratedDeriv n (ρ : ℝ → ℂ) (x-y)).re = _
    rw [Complex.mul_re, hDre, hDim, mul_zero, sub_zero, mul_comm]
  dsimp only
  rw [hjet]
  obtain ⟨hi, hbound⟩ := real_centered_kernel_sq_integrable (fun y => (f y).re) k
    (Complex.continuous_re.comp f.continuous).measurable (Complex.continuous_re.comp D.continuous).measurable
    hf₂re hr.le hβ hks hkB
  exact ⟨hi, hbound.trans (mul_le_mul_of_nonneg_left hn (sq_nonneg _))⟩


end KS.Stability
