import KS.Stability.PhysicalSpace.SlopeRemoveRadius
import KS.Stability.PhysicalSpace.SlopeEndpointLimit
open MeasureTheory Set SchwartzMap Filter
namespace KS.Stability

theorem slope_kernel_weight_mass_integrable (w : ℝ → ℝ) (hw : Continuous w)
    (hb : ∀ x, |w x| ≤ 1) (z : L2) (ρ : Schwartz) (hc : HasCompactSupport (ρ : ℝ → ℂ)) :
    let V := conservative_convolution z ρ
    Integrable (fun x => w x*(V x)^2) volume := by
  intro V
  have H := (slope_fixed_kernel_sq ρ hc 0).choose_spec.2 z
  have hV := smooth_real_convolution 1 z ((Lp.memLp z).locallyIntegrable (by norm_num)) ρ hc
  change Integrable (fun x => (V x)^2) volume ∧ _ at H
  apply H.1.mono' (hw.mul (hV.continuous.pow 2)).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  change |w x*(V x)^2| ≤ _
  rw [abs_mul,abs_of_nonneg (sq_nonneg (V x))]
  simpa using mul_le_mul_of_nonneg_right (hb x) (sq_nonneg (V x))

/-- The two endpoint traces are taken for the same regularization, while
the growing spatial cutoff no longer appears in the resulting inequality. -/
theorem slope_fixed_rect_to_endpoints (w : ℝ → ℝ) (hw : Continuous w) (hb : ∀ x, |w x| ≤ 1)
    (z₀ z₁ : L2) (ρ : Schwartz) (hc : HasCompactSupport (ρ : ℝ → ℂ)) (N P A : ℝ) :
    let V := conservative_convolution z₀ ρ
    let W := conservative_convolution z₁ ρ
    (∀ R : ℝ, 1 ≤ R → (∫ x in -(3*R)..3*R,
      (w x*(physicalLinearizedHeightCutoff R x)^2)*((W x)^2-(V x)^2)/2) ≤ N+P*(A/R)) →
    ((∫ x, w x*(W x)^2)-(∫ x,w x*(V x)^2))/2 ≤ N := by
  intro V W H
  let g := fun x => (w x*(W x)^2-w x*(V x)^2)/2
  have h₀ := slope_kernel_weight_mass_integrable w hw hb z₀ ρ hc
  have h₁ := slope_kernel_weight_mass_integrable w hw hb z₁ ρ hc
  have hg : Integrable g volume := (h₁.sub h₀).div_const 2
  have he : (∫ x, g x) = ((∫ x, w x*(W x)^2)-(∫ x,w x*(V x)^2))/2 := by
    change (∫ x,(w x*(W x)^2-w x*(V x)^2)/2) = _
    rw [integral_div,integral_sub h₁ h₀]
  rw [← he]
  apply remove_slope_outer_radius g hg N P A
  intro R hR
  apply le_trans (le_of_eq ?_) (H R hR)
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only [g]; ring

end KS.Stability

