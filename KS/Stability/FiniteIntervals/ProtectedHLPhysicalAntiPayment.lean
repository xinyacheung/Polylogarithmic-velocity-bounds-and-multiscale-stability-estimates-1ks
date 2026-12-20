import KS.Stability.FiniteIntervals.ProtectedHLAntiPayment

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

/-- The anti-diffusive payment on the actual long KS path and its
same-height Gibbs test. Boundary divergences and both cutoff fluxes are
visible. No smallness condition on eta^2/nu is introduced. -/
theorem physicalKS_finiteProtectedHL_antidiffusive_pointwise_payment (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p s x₀ r L τ x temp eps ψt ψx χt χx m V : ℝ}
    (hL : 0<L) (ht : 0<s+r^4*(L*τ)) (htemp : 0<temp) (heps : 0<eps)
    (hV : 0≤V) (ψ χ : ℝ → ℝ → ℝ) (hχ : 0≤χ τ x)
    (hψt : HasDerivAt (fun t => ψ t x) ψt τ)
    (hψx : HasDerivAt (ψ τ) ψx x)
    (hχt : HasDerivAt (fun t => χ t x) χt τ)
    (hχx : HasDerivAt (χ τ) χx x) :
    let U := finiteProtectedHLSlowVelocity φ hφ p s x₀ r L τ
    let H := finiteProtectedHLSlowHeight φ hφ p s x₀ r L
    let wt := finiteProtectedHLGibbsWeight ψ H χ temp τ
    let ν := (L^3)⁻¹
    let η := r^2/L
    let edge := Real.exp ((ψ τ x-H τ x)/temp)*χx
    let v := U x-m
    let g := fun y => (U y-m)^3/6-V*(U y-m)/2
    wt x*(temp*η*(deriv U x)^2+η*((ψx-m)*v-(v^2+V)/2)*deriv U x)≤
      eps*temp*ν*wt x*(iteratedDeriv 2 U x)^2+
      (temp*η^2/(4*eps*ν))*wt x*v^2+
      (η/temp)*wt x*((ψx-m)^2*v^2+v^4+V^2+V*v^2)+
      temp*η*deriv (fun y => wt y*((U y-m)*deriv U y)) x+
      η*deriv (fun y => wt y*g y) x-
      temp*η*edge*v*deriv U x-η*edge*g x := by
  dsimp only
  obtain ⟨_,hWt⟩ := physicalKS_finiteProtectedHL_gibbs_weight_derivatives φ hφ
    (p := p) (x₀ := x₀) (temp := temp) hL ht ψ χ hψt hψx hχt hχx
  have hw : 0≤finiteProtectedHLGibbsWeight ψ
      (finiteProtectedHLSlowHeight φ hφ p s x₀ r L) χ temp τ x := by
    exact mul_nonneg (Real.exp_pos _).le hχ
  exact finiteProtectedHL_antidiffusive_pointwise_payment htemp
    (by positivity : 0<(L^3)⁻¹) heps (by positivity : 0≤r^2/L) hV hw
    ((finiteProtectedHLSlowVelocity_space_smooth φ hφ ht).of_le
      (by norm_num : (2 : ℕ∞ω)≤4)) hWt


end KS.Stability
