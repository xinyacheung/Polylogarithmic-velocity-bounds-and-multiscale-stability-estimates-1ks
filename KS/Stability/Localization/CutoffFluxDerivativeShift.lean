import KS.Stability.Estimates.TruncatedInverseLinearity

open MeasureTheory Set Filter
open scoped FourierTransform ContDiff

namespace KS.Stability

/-- Only the nonlinear cutoff flux transfers derivatives back to the
source. The kernel order remains two in every higher-jet step; the
separated shell slots continue using their original higher-order kernels. -/
theorem localQuartic_move_derivatives_to_cutoff_flux
    {ε τ : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) (hτ : τ ∈ Ioc (0 : ℝ) 1)
    (n : ℕ) (f : ℝ → ℂ) (hf : ContDiff ℝ n f)
    (hfi : ∀ j ≤ n, Integrable (iteratedDeriv j f))
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAf : ∀ y, ‖f y‖ ≤ A) (hBf : ∀ y, ‖iteratedDeriv n f y‖ ≤ B)
    (x : ℝ) :
    (∫ y, 𝓕⁻ (localQuarticMultiplier (2+n) ε τ) (x-y)*f y) =
      ∫ y, 𝓕⁻ (localQuarticMultiplier 2 ε τ) (x-y)*iteratedDeriv n f y := by
  have h₀ : Integrable f := by simpa only [iteratedDeriv_zero] using hfi 0 (Nat.zero_le n)
  have Ef : 𝓕 (iteratedDeriv n f) = fun ξ =>
      ((((2*Real.pi*ξ : ℝ) : ℂ)*Complex.I)^n)*𝓕 f ξ := by
    funext ξ
    have H := congrFun (Real.fourier_iteratedDeriv (N := (n : ℕ∞)) (n := n) hf
      (fun j hj => hfi j (by exact_mod_cast hj)) le_rfl) ξ
    rw [H]
    simp only [smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_ofNat]
    congr 2
    ring
  rw [← localQuartic_fourier_inversion_pointwise (2+n) hε hτ f h₀ hf.continuous A hA hAf x,
    ← localQuartic_fourier_inversion_pointwise 2 hε hτ (iteratedDeriv n f) (hfi n le_rfl)
      (hf.continuous_iteratedDeriv n le_rfl) B hB hBf x]
  apply congrArg (fun m : ℝ → ℂ => 𝓕⁻ m x)
  funext ξ
  rw [Ef]
  simp only [localQuarticMultiplier,pow_add]
  ring


end KS.Stability
