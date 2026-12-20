import KS.Stability.Estimates.TimeTriangleSwap
open Set Filter MeasureTheory
namespace KS.Stability
/-- Each column is a fixed spatial test. The second row of fixed tests is
its derivative in the parameter. Integrating over the time triangle gives
the exact moving-test law with the same signed time derivative. -/
theorem moving_test_diagonal (a b : ℝ) (hab : a≤b) (E Q F K : ℝ → ℝ → ℝ)
    (hi : Integrable (Function.uncurry K) ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))))
    (i₁ : IntervalIntegrable (fun r => F r b) volume a b)
    (i₂ : IntervalIntegrable (fun r => F r r) volume a b)
    (i₃ : IntervalIntegrable (fun r => Q r r) volume a b)
    (i₄ : IntervalIntegrable (fun r => Q a r) volume a b)
    (hE : E b b-E a b=∫ r in a..b,F r b)
    (hA : E a b-E a a=∫ r in a..b,Q a r)
    (hF : ∀ᵐ r ∂volume.restrict (Ioc a b),F r b-F r r=∫ t in r..b,K r t)
    (hQ : ∀ᵐ t ∂volume.restrict (Ioc a b),Q t t-Q a t=∫ r in a..t,K r t) :
    E b b-E a a=∫ r in a..b,F r r+Q r r := by
  have H := time_triangle_swap a b hab K hi
  have h₁ : (∫ r in a..b,F r b-F r r)=(∫ r in a..b,∫ t in r..b,K r t) := by
    rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab]
    exact integral_congr_ae hF
  have h₂ : (∫ t in a..b,Q t t-Q a t)=(∫ t in a..b,∫ r in a..t,K r t) := by
    rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab]
    exact integral_congr_ae hQ
  rw [intervalIntegral.integral_sub i₁ i₂] at h₁
  rw [intervalIntegral.integral_sub i₃ i₄] at h₂
  rw [intervalIntegral.integral_add i₂ i₃]
  linarith only [hE,hA,h₁,h₂,H]
end KS.Stability