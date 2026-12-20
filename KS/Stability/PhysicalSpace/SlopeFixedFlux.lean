import KS.Stability.PhysicalSpace.SlopeFixedKernel

open MeasureTheory Filter Set SchwartzMap
namespace KS.Stability

/-- On a bounded physical background, the same conservative product is also
an L² datum. This is used only for the outer-cutoff error at fixed kernel. -/
theorem flux_fixed_kernel_sq (ρ : Schwartz) (hc : HasCompactSupport (ρ : ℝ → ℂ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (U : ℝ → ℝ) (M : ℝ) (_ : Continuous U) (_ : ∀ x, |U x| ≤ M) (z : L2),
      let F := conservative_convolution (fun y => (U y : ℂ)*z y) ρ
      Integrable (fun x => (F x)^2) volume ∧ (∫ x, (F x)^2) ≤ B*(M^2*‖z‖^2) := by
  obtain ⟨B,hB,H⟩ := slope_fixed_kernel_sq ρ hc 0
  refine ⟨B,hB,?_⟩
  intro U M hu hM z F
  let g := fun y => (U y : ℂ)*z y
  have hm : AEStronglyMeasurable g volume :=
    (Complex.continuous_ofReal.comp hu).aestronglyMeasurable.mul (Lp.aestronglyMeasurable z)
  have hb (x : ℝ) : ‖g x‖ ≤ M*‖z x‖ := by
    change ‖(U x : ℂ)*z x‖ ≤ _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
  have hg := (Lp.memLp z).of_le_mul hm (.of_forall hb)
  let f : L2 := hg.toLp g
  have he : (f : ℝ → ℂ) =ᵐ[volume] g := hg.coeFn_toLp
  have hF : F = conservative_convolution f ρ := by
    funext x
    apply congrArg Complex.re
    exact integral_congr_ae (he.symm.mono fun y hy => congrArg (· * ρ (x-y)) hy)
  have hn : ‖f‖^2 ≤ M^2*‖z‖^2 := by
    rw [l2_norm_sq_eq_integral,l2_norm_sq_eq_integral,← integral_const_mul]
    apply integral_mono_ae (Lp.memLp f).norm.integrable_sq ((Lp.memLp z).norm.integrable_sq.const_mul _)
    filter_upwards [he] with x hx
    rw [hx,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb x) 2
  rw [hF]
  exact ⟨(H f).1,(H f).2.trans (mul_le_mul_of_nonneg_left hn hB)⟩

end KS.Stability
