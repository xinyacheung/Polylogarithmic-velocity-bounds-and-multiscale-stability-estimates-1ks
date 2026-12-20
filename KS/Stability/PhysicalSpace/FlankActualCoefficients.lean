import KS.Stability.PhysicalSpace.SlopeClassicalTime

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

/-- The locally sampled weight is now differentiable in time on the
actual positive-time background, including the unsampled center. -/
theorem physicalTwoFlankWeight_time_differentiable_actual (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (r : ℝ) (hr : 0 < r)
    {K : ℝ} (hK : 0 < K) (r₀ r₁ : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    DifferentiableAt ℝ (fun τ => physicalTwoFlankWeight φ hφ r hr K r₀ r₁ τ x) t :=
  physicalTwoFlankWeight_time_differentiable φ hφ r hr hK r₀ r₁ ht x
    (hasDerivAt_physicalKSHeightSlope_time φ hφ ht x).differentiableAt

/-- Exact joint coefficient identity for the actual two-flank weight
and the ancestor weight wherever the ancestor time and spatial jets
exist. In particular no pointwise time hypothesis on U is needed. -/
theorem physicalTwoFlankWeight_joint_coefficients_actual (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (r : ℝ) (hr : 0 < r)
    {K : ℝ} (hK : 0 < K) {r₀ r₁ : ℝ} (h₀ : 0 ≤ r₀) (h₁ : r₀ < r₁)
    (hR : 0 < 1-3*r₁^4/20) {t : ℝ} (ht : 0 < t) (x : ℝ)
    (B : ℝ → ℝ → ℝ) (hb : Differentiable ℝ (B t))
    (hb₂ : DifferentiableAt ℝ (deriv (B t)) x)
    (hbₜ : DifferentiableAt ℝ (fun τ => B τ x) t) :
    let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁
    let U := physicalKSHeightSlope φ hφ
    let b₀ := fun τ y => -(Real.log (w τ y))/2
    let C := fun τ y => B τ y+b₀ τ y
    let A := deriv (B t)
    let A₀ := deriv (b₀ t)
    let m := deriv (U t) x/2-(deriv (fun τ => B τ x) t+U t x*A x)
    Real.exp (-C t x) = Real.sqrt (w t x)*Real.exp (-B t x) ∧
    deriv (C t) x = A x+A₀ x ∧
    deriv (deriv (C t)) x = deriv A x+deriv A₀ x ∧
    deriv (U t) x/2-(deriv (fun τ => C τ x) t+U t x*deriv (C t) x) =
      m+(deriv (fun τ => Real.log (w τ x)) t+U t x*deriv (fun y => Real.log (w t y)) x)/2 :=
  physicalTwoFlankWeight_joint_coefficients φ hφ r hr hK h₀ h₁ hR ht x B hb hb₂ hbₜ
    (hasDerivAt_physicalKSHeightSlope_time φ hφ ht x).differentiableAt


end KS.Stability
