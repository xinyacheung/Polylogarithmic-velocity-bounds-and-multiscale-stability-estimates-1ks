import KS.Stability.FiniteIntervals.ProtectedHLActualPressurePayment

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

/-- Centered entropy with the SAME constants m and V, before their
definition by the normalized compact weight. The four derivative terms
are kept individually: no temporal derivative of the third jet is used. -/
theorem physicalKS_finiteProtectedHL_centered_entropy_identity (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p s x₀ r L τ x temp ψt ψx χt χx m V : ℝ}
    (hL : 0<L) (ht : 0<s+r^4*(L*τ)) (htemp : temp≠0)
    (ψ χ : ℝ → ℝ → ℝ)
    (hψt : HasDerivAt (fun t => ψ t x) ψt τ)
    (hψx : HasDerivAt (ψ τ) ψx x)
    (hχt : HasDerivAt (fun t => χ t x) χt τ)
    (hχx : HasDerivAt (χ τ) χx x) :
    let U := finiteProtectedHLSlowVelocity φ hφ p s x₀ r L
    let F := finiteProtectedHLSlowHeight φ hφ p s x₀ r L
    let wt := finiteProtectedHLGibbsWeight ψ F χ temp
    let ν := (L^3)⁻¹
    let η := r^2/L
    let v := U τ x-m
    let J := finiteProtectedHLEntropyStress (U τ) ν η m x
    let e := r^6*physicalKSHeightLinearTerm φ hφ (s+r^4*(L*τ))
      (x₀+r*(L*x)+p*((s+r^4*(L*τ))-s))
    temp*(deriv (fun t => wt t x*((U t x-m)^2/2)) τ+
      deriv (fun y => wt τ y*(finiteProtectedHLEntropyFlux (U τ y) m-
        finiteProtectedHLEntropyStress (U τ) ν η m y)) x)-
      (temp*V/2)*(deriv (fun t => wt t x) τ+m*deriv (wt τ) x)=
    -wt τ x*(v^4/12+V*v^2/4+temp*ν*(iteratedDeriv 2 (U τ) x)^2)+
    wt τ x*((ψt+m*ψx-m^2/2)*(v^2-V)/2+(ψx-m)*v^3/3)+
    wt τ x*(temp*η*(deriv (U τ) x)^2-e*(v^2-V)/2-(ψx-U τ x)*J)+
    temp*Real.exp ((ψ τ x-F τ x)/temp)*
      (χt*(v^2-V)/2+χx*(finiteProtectedHLEntropyFlux (U τ x) m-J-m*V/2)) := by
  intro U F wt ν η v J e
  have hs := physicalKS_finiteProtectedHL_gibbs_entropy_source φ hφ
    (p := p) (x₀ := x₀) (temp := temp) hL ht m ψ χ hψt hψx hχt hχx
  obtain ⟨hWt,hWx⟩ := physicalKS_finiteProtectedHL_gibbs_weight_derivatives φ hφ
    (p := p) (x₀ := x₀) (temp := temp) hL ht ψ χ hψt hψx hχt hχx
  have he := finiteProtectedHLSlowHeight_linear_residual φ hφ
    (p := p) (x₀ := x₀) hL ht x
  change -ν*iteratedDeriv 3 (U τ) x-η*deriv (U τ) x=e at he
  change deriv (fun t => wt t x*((U t x-m)^2/2)) τ+
      deriv (fun y => wt τ y*(finiteProtectedHLEntropyFlux (U τ y) m-
        finiteProtectedHLEntropyStress (U τ) ν η m y)) x=_ at hs
  change HasDerivAt (fun t => wt t x) _ τ at hWt
  change HasDerivAt (wt τ) _ x at hWx
  rw [hs,hWt.deriv,hWx.deriv,←he]
  dsimp only [U,F,wt,ν,η,v,J]
  unfold finiteProtectedHLEntropyFlux
  field_simp [htemp]
  ring


end KS.Stability
