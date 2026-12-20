import KS.Stability.PhysicalSpace.FlankLocalBounds

open Set Filter MeasureTheory SchwartzMap

namespace KS.Stability

/-- The actual sample's temporal derivative has the three costs
of the fourth-order term, second-order term, and conserved flux.
Only the appropriate physical flank is used in each cost. -/
theorem physicalFlankSample_scaled_time_bound (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (r : ℝ) (hr : r ≠ 0) {t : ℝ}
    (ht : 0 < t) (x M : ℝ) (hU : ∀ y, r⁻¹*(x-y) ∈ Icc (1 : ℝ) 2 →
      |physicalKSHeightSlope φ hφ t y| ≤ M) :
    let V := physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel (physicalFlankKernel r hr) x)
    let c := fun j => ∫ y, |(schwartzDerivative j unitFlankKernel y).re|
    |deriv V t| ≤ M*(|r|⁻¹)^4*c 4 + M*(|r|⁻¹)^2*c 2 + M^2*|r|⁻¹*c 1/2 := by
  dsimp only
  let ρ := physicalFlankKernel r hr
  let U := physicalKSHeightSlope φ hφ t
  let f := fun j y => (iteratedDeriv j (ρ : ℝ → ℂ) (x-y)).re*U y
  have fi (n : ℕ) : Integrable (f n) := by
    let ψ := centeredLinearizedHeightKernel (schwartzDerivative n ρ) x
    have H := integrable_schwartz_mul_L2 ψ (h1D1 (globalHeightTimeExtend φ hφ t))
    refine ((H.re).const_mul 2).congr ?_
    filter_upwards [physicalKSHeightSlope_eq_twice_global_ae φ hφ ht] with y hy
    let u := h1D1 (globalHeightTimeExtend φ hφ t)
    change U y = 2*(u y).re ∧ (u y).im = 0 at hy
    change 2*(ψ y*u y).re = f n y
    rw [Complex.mul_re,hy.2,mul_zero,sub_zero]
    change 2*((centeredLinearizedHeightKernel (schwartzDerivative n ρ) x y).re*(u y).re) = _
    rw [centeredLinearizedHeightKernel_apply,schwartzDerivative_coe]
    dsimp [f]
    rw [hy.1]
    ring
  have hx (n : ℕ) : |∫ y, f n y| ≤
      M*(|r|⁻¹)^n*(∫ u, |(schwartzDerivative n unitFlankKernel u).re|) := by
    have h := physicalFlankSample_scaled_spatial_bound φ hφ r hr ht n x M hU
    rw [(physicalKSFlankSample_spatial_jets φ hφ ρ
      (physicalFlankKernel_spec r hr).1 ht n).2] at h
    change |∫ y, (centeredLinearizedHeightKernel (schwartzDerivative n ρ) x y).re*U y| ≤ _ at h
    simpa only [centeredLinearizedHeightKernel_apply,schwartzDerivative_coe,f] using h
  have he : deriv (physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel ρ x)) t =
      -(∫ y, f 4 y)-(∫ y, f 2 y)-
        (∫ y, (deriv (ρ : ℝ → ℂ) (x-y)).re*(U y)^2)/2 := by
    rw [(physicalKSFlankSample_centered_time_deriv φ hφ ρ x ht).deriv]
    simp_rw [Complex.sub_re,Complex.neg_re,sub_mul,neg_mul]
    change (∫ y, -f 4 y - f 2 y) - _ = _
    have hi : Integrable (fun y => -f 4 y) := (fi 4).neg
    have H := integral_sub hi (fi 2)
    rw [show (∫ y, -f 4 y) = -(∫ y, f 4 y) from integral_neg _] at H
    exact congrArg (fun z : ℝ => z - (∫ y, (deriv (ρ : ℝ → ℂ) (x-y)).re*(U y)^2)/2) H
  rw [he]
  have hlin : |-(∫ y, f 4 y)-(∫ y, f 2 y)| ≤ |∫ y, f 4 y|+|∫ y, f 2 y| := by
    simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (-(∫ y, f 4 y)) (-(∫ y, f 2 y))
  have htri (a b : ℝ) : |a-b| ≤ |a|+|b| := by
    simpa only [sub_eq_add_neg,abs_neg] using abs_add_le a (-b)
  apply (htri _ _).trans
  rw [abs_div,abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  exact add_le_add (hlin.trans (add_le_add (hx 4) (hx 2)))
    (div_le_div_of_nonneg_right (physicalFlankSample_scaled_flux_bound φ hφ r hr x M hU) (by norm_num))


end KS.Stability
