import KS.Stability.Clamped.DaviesGenerator

open Set
namespace KS.Stability

/-- Raw bounds for a truncated weight and a physical drift give the
generator caps at scales k² and k⁴, uniform in the truncation level. -/
theorem davies_scaled_caps (w U : ℝ → ℝ) (hw : Differentiable ℝ w) (hu : Differentiable ℝ U)
    {x k A₁ A₂ A₄ Q : ℝ} (hk : 1 ≤ k) (h₂ : 0 ≤ A₂) (hp : 0 ≤ w x)
    (h₁ : |deriv w x| ≤ A₁*k*w x) (h₂w : |iteratedDeriv 2 w x| ≤ A₂*k^2*w x)
    (h₄w : |iteratedDeriv 4 w x| ≤ A₄*k^4*w x)
    (hU : |U x| ≤ k^3) (hq : |deriv U x| ≤ Q*k^4) :
    w x+2*iteratedDeriv 2 w x ≤ ((1+2*A₂)*k^2)*w x ∧
    deriv (w*U) x-iteratedDeriv 4 w x-iteratedDeriv 2 w x ≤ (A₁+Q+A₄+A₂)*k^4*w x := by
  have hk₂ : 1 ≤ k^2 := one_le_pow₀ hk
  have hk₂₄ : k^2 ≤ k^4 := by simpa using pow_le_pow_right₀ hk (show 2 ≤ 4 by decide)
  have he := mul_le_mul_of_nonneg_right hk₂ hp
  have H := (le_abs_self _).trans h₂w
  refine ⟨by linarith only [H,he],?_⟩
  have H' := mul_le_mul h₁ hU (abs_nonneg _) ((abs_nonneg _).trans h₁)
  have H₁ := le_abs_self (deriv w x*U x)
  rw [abs_mul] at H₁
  have Hq := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hq) hp
  have HB := (neg_le_abs _).trans h₄w
  have HC := (neg_le_abs _).trans h₂w
  have HS := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk₂₄ h₂) hp
  rw [((hw x).hasDerivAt.mul (hu x).hasDerivAt).deriv]
  linarith only [H₁,H',Hq,HB,HC,HS]

theorem davies_scaled_rate (k A₁ A₂ A₄ Q : ℝ) :
    ((1+2*A₂)*k^2)*(2*((1+2*A₂)*k^2)+(A₁*k)^2)+(A₁+Q+A₄+A₂)*k^4/2 =
      ((1+2*A₂)*(2*(1+2*A₂)+A₁^2)+(A₁+Q+A₄+A₂)/2)*k^4 := by ring

end KS.Stability