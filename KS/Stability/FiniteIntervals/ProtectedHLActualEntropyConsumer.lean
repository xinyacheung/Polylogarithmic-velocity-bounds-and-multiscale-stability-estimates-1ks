import KS.Stability.FiniteIntervals.ProtectedHLCenteredEntropy

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

/-- Actual centered relative entropy after jointly paying all fourth and
anti-diffusive current terms. The remaining geometric and ring terms are
explicit. This is a pointwise root for subsequent normalized integration. -/
theorem physicalKS_finiteProtectedHL_actual_entropy_consumer (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p s x₀ r L τ x temp eps ψt χt χx m V D B C psixx : ℝ}
    (hL : 0<L) (ht : 0<s+r^4*(L*τ)) (htemp : 0<temp) (heps : 0<eps)
    (ψ χ : ℝ → ℝ → ℝ) (psix : ℝ → ℝ) (hχ : 0≤χ τ x)
    (hψt : HasDerivAt (fun t => ψ t x) ψt τ)
    (hψx : HasDerivAt (ψ τ) (psix x) x)
    (hψxx : HasDerivAt psix psixx x)
    (hχt : HasDerivAt (fun t => χ t x) χt τ)
    (hχx : HasDerivAt (χ τ) χx x)
    (hV : 0≤V) (hphi : |psix x-m|≤D) (hconc : psixx≤0)
    (hv : |finiteProtectedHLSlowVelocity φ hφ p s x₀ r L τ x-m|≤2)
    (hDB : D≤B) (hB : 1≤B) (hcurv : |temp*psixx|≤C*D^2) :
    let U := finiteProtectedHLSlowVelocity φ hφ p s x₀ r L
    let F := finiteProtectedHLSlowHeight φ hφ p s x₀ r L
    let wt := finiteProtectedHLGibbsWeight ψ F χ temp
    let ν := (L^3)⁻¹
    let η := r^2/L
    let v := U τ x-m
    let J := finiteProtectedHLEntropyStress (U τ) ν η m x
    let edge := Real.exp ((ψ τ x-F τ x)/temp)*χx
    let div0 := temp*(deriv (fun t => wt t x*((U t x-m)^2/2)) τ+
      deriv (fun y => wt τ y*(finiteProtectedHLEntropyFlux (U τ y) m-
        finiteProtectedHLEntropyStress (U τ) ν η m y)) x)-
      (temp*V/2)*(deriv (fun t => wt t x) τ+m*deriv (wt τ) x)
    wt τ x*(v^4/12+V*v^2/4+(1-5*eps)*temp*ν*(iteratedDeriv 2 (U τ) x)^2)≤
      -div0+wt τ x*((ψt+m*psix x-m^2/2)*(v^2-V)/2+(psix x-m)*v^3/3)+
      ((ν/temp^3)*finiteProtectedHLFourthCostCoefficient B C eps+4*η/temp)*
        wt τ x*(D^2+v^4+V^2)+(temp*η^2/(4*eps*ν))*wt τ x*v^2+
      finiteProtectedHLPressureBoundary (U τ) (wt τ) psix x m V D ν η eps temp edge+
      temp*Real.exp ((ψ τ x-F τ x)/temp)*
        (χt*(v^2-V)/2+χx*(finiteProtectedHLEntropyFlux (U τ x) m-J-m*V/2)) := by
  intro U F wt ν η v J edge div0
  have hi := physicalKS_finiteProtectedHL_centered_entropy_identity φ hφ
    (p := p) (x₀ := x₀) (m := m) (V := V) hL ht htemp.ne' ψ χ hψt hψx hχt hχx
  have hp := physicalKS_finiteProtectedHL_actual_pressure_payment φ hφ
    (p := p) (x₀ := x₀) hL ht htemp heps ψ χ psix hχ hψt hψx hψxx hχt hχx
    hV hphi hconc hv hDB hB hcurv
  dsimp only at hi hp
  dsimp only [U,F,wt,ν,η,v,J,edge,div0]
  simp only [div_eq_mul_inv] at hi hp ⊢
  nlinarith only [hi,hp]


end KS.Stability
