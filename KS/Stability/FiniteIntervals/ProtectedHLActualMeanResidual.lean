import KS.Stability.FiniteIntervals.ProtectedHLMeanResidual

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

theorem physicalKS_finiteProtectedHL_actual_mean_residual (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p s x₀ r L τ x temp eps ψt χt χx m D B sigma : ℝ}
    (hL : 0<L) (ht : 0<s+r^4*(L*τ)) (htemp : 0<temp) (heps : 0<eps)
    (ψ χ : ℝ → ℝ → ℝ) (psix : ℝ → ℝ) (hχ : 0≤χ τ x)
    (hψt : HasDerivAt (fun t => ψ t x) ψt τ)
    (hψx : HasDerivAt (ψ τ) (psix x) x)
    (hχt : HasDerivAt (fun t => χ t x) χt τ)
    (hχx : HasDerivAt (χ τ) χx x)
    (hsigma : |sigma|≤1) (hphi : |psix x-m|≤D)
    (hv : |finiteProtectedHLSlowVelocity φ hφ p s x₀ r L τ x-m|≤2)
    (hDB : D≤B) :
    let U := finiteProtectedHLSlowVelocity φ hφ p s x₀ r L τ
    let F := finiteProtectedHLSlowHeight φ hφ p s x₀ r L
    let wt := finiteProtectedHLGibbsWeight ψ F χ temp τ
    let ν := (L^3)⁻¹
    let η := r^2/L
    let edge := Real.exp ((ψ τ x-F τ x)/temp)*χx
    let e := r^6*physicalKSHeightLinearTerm φ hφ (s+r^4*(L*τ))
      (x₀+r*(L*x)+p*((s+r^4*(L*τ))-s))
    sigma*D*wt x*e≤
      eps*temp*ν*wt x*(iteratedDeriv 2 U x)^2+
      (ν/temp^3)*(2*(B^2+4)/(4*eps))*wt x*D^2+
      (η/temp)*wt x*(3*D^2+(U x-m)^4)-
      ν*sigma*D*deriv (fun y => wt y*iteratedDeriv 2 U y) x-
      η*sigma*D*deriv (fun y => wt y*(U y-m)) x+
      ν*sigma*D*edge*iteratedDeriv 2 U x+η*sigma*D*edge*(U x-m) := by
  intro U F wt ν η edge e
  obtain ⟨_,hWt⟩ := physicalKS_finiteProtectedHL_gibbs_weight_derivatives φ hφ
    (p := p) (x₀ := x₀) (temp := temp) hL ht ψ χ hψt hψx hχt hχx
  have he := finiteProtectedHLSlowHeight_linear_residual φ hφ
    (p := p) (x₀ := x₀) hL ht x
  change -ν*iteratedDeriv 3 U x-η*deriv U x=e at he
  rw [←he]
  exact finiteProtectedHL_mean_residual_payment htemp (by dsimp [ν]; positivity)
    heps (by dsimp [η]; positivity) (mul_nonneg (Real.exp_pos _).le hχ) hsigma hv hphi hDB
    ((finiteProtectedHLSlowVelocity_space_smooth φ hφ ht).of_le (by norm_num : (3:ℕ∞ω)≤4)) hWt
end KS.Stability