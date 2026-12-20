import KS.Stability.PhysicalSpace.ActualCutSlope
import KS.Stability.PhysicalSpace.LinearizedHeightKernelL2

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal
namespace KS.Stability

/-- All fixed-kernel spatial jets of an arbitrary L² datum. The kernel
constant precedes every datum and can therefore be used on a whole orbit. -/
theorem slope_fixed_kernel_sq (ρ : Schwartz) (hcρ : HasCompactSupport (ρ : ℝ → ℂ)) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : L2,
      let V := conservative_convolution z ρ
      Integrable (fun x => (iteratedDeriv n V x)^2) volume ∧
        (∫ x, (iteratedDeriv n V x)^2) ≤ B*‖z‖^2 := by
  let D := schwartzDerivative n ρ
  let k := fun y => ‖D y‖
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
    change ‖D y‖ = 0
    rw [hh, norm_zero]
  let β := (SchwartzMap.seminorm ℝ 0 0) D
  have hβ : 0 ≤ β := apply_nonneg _ _
  have hkB (y : ℝ) : |k y| ≤ β :=
    by simpa only [k,abs_of_nonneg (norm_nonneg _)] using SchwartzMap.norm_le_seminorm ℝ D y
  refine ⟨(2*r*β)^2,sq_nonneg _,?_⟩
  intro z V
  have hm := (Lp.stronglyMeasurable z).measurable.norm
  have hf₂ := (Lp.memLp z).norm.integrable_sq
  have hh := real_centered_kernel_sq_integrable (fun y => ‖z y‖) k hm D.continuous.norm.measurable hf₂ hr.le hβ hks hkB
  let A := fun x => ∫ y, k (x-y)*‖z y‖
  have hl := (Lp.memLp z).locallyIntegrable (by norm_num)
  have hcV : ContDiff ℝ n V := smooth_real_convolution n z hl ρ hcρ
  have hJ : Continuous (iteratedDeriv n V) := hcV.continuous_iteratedDeriv n le_rfl
  have hb (x : ℝ) : |iteratedDeriv n V x| ≤ A x := by
    change |iteratedDeriv n (conservative_convolution z ρ) x| ≤ _
    rw [conservative_convolution_jet _ hl ρ hcρ n x]
    refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans_eq ?_)
    apply integral_congr_ae
    filter_upwards with y
    rw [norm_mul,mul_comm]
  have hb₂ (x : ℝ) : (iteratedDeriv n V x)^2 ≤ (A x)^2 := by
    rw [← sq_abs (iteratedDeriv n V x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
  have hi : Integrable (fun x => (iteratedDeriv n V x)^2) volume :=
    hh.1.mono' (hJ.pow 2).aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hb₂ x)
  refine ⟨hi,(integral_mono hi hh.1 hb₂).trans ?_⟩
  rw [l2_norm_sq_eq_integral]
  exact hh.2

end KS.Stability
