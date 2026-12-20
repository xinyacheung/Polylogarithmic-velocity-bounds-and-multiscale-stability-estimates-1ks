import KS.Stability.Estimates.NaturalFourierKernelL1
import KS.Fourier.L2Multiplier

open MeasureTheory
open scoped FourierTransform NNReal

namespace KS.Stability

/-- Frequency dilation with its exact real kernel Jacobian. -/
theorem inverseFourier_positive_dilation (f : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    𝓕⁻ (fun ξ => f (a*ξ)) x = a⁻¹ • 𝓕⁻ f (x/a) := by
  rw [Real.fourierInv_eq',Real.fourierInv_eq']
  let G := fun v : ℝ => Complex.exp ((↑(2*Real.pi*(v*(x/a)) : ℝ))*Complex.I) • f v
  have H := Measure.integral_comp_mul_left G a
  rw [abs_of_pos (inv_pos.mpr ha)] at H
  convert H using 1
  · apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro v
    dsimp only [G]
    rw [show inner ℝ v x = (a*v)*(x/a) by
      simp only [Real.inner_apply]
      field_simp [ha.ne']]
  · simp only [G,Real.inner_apply]
/-- The correctly normalized angular multiplier for the derivative of
order j and the second-order coefficient b after natural dilation. -/
noncomputable def naturalQuarticAngularMultiplier (j : ℕ) (b : ℝ) (z : ℝ) : ℂ :=
  ((z : ℂ)*Complex.I)^j * (Real.exp (-(z^4)+b*z^2) : ℂ)

/-- Exact normalization of the real KS Fourier symbol, with its
actual physical 2π convention. The short-time parameter is squared
after taking the fourth root of physical time. -/
theorem physical_quartic_multiplier_normalized (j : ℕ) (τ : ℝ≥0) (hτ : 0 < τ) (ξ : ℝ) :
    let r := (τ : ℝ)^(1/4 : ℝ)
    ((((2*Real.pi*ξ : ℝ) : ℂ)*Complex.I)^j * frequencyMultiplier 0 τ ξ) =
      ((r⁻¹ : ℝ) : ℂ)^j*naturalQuarticAngularMultiplier j (r^2) ((2*Real.pi*r)*ξ) := by
  dsimp only
  let r := (τ : ℝ)^(1/4 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos hτ _
  have hr₄ : r^4 = (τ : ℝ) := by
    simpa [r,one_div] using Real.rpow_inv_natCast_pow τ.property (show (4 : ℕ) ≠ 0 by decide)
  have hscale : r⁻¹*((2*Real.pi*r)*ξ) = 2*Real.pi*ξ := by field_simp [hr.ne']
  have hexp : -(τ : ℝ)*linearSymbol 0 (2*Real.pi*ξ) =
      -((2*Real.pi*r)*ξ)^4+r^2*((2*Real.pi*r)*ξ)^2 := by
    rw [← hr₄]
    dsimp only [linearSymbol]
    ring
  change _ = ((r⁻¹ : ℝ) : ℂ)^j*naturalQuarticAngularMultiplier j (r^2) ((2*Real.pi*r)*ξ)
  rw [frequencyMultiplier,linearMultiplier,hexp,naturalQuarticAngularMultiplier,← mul_assoc,← mul_pow]
  congr 2
  rw [← mul_pow,← mul_assoc,← Complex.ofReal_mul,hscale]


end KS.Stability
