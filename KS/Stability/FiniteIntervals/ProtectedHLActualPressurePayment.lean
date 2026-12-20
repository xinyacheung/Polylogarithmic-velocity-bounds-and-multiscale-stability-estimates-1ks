import KS.Stability.FiniteIntervals.ProtectedHLPressurePayment

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

/-- Actual KS residual and actual central entropy stress, tested with
the SAME actual-height Gibbs weight. All dissipative charges are shared;
the anti-diffusive floor and the entire boundary/ring expression survive. -/
theorem physicalKS_finiteProtectedHL_actual_pressure_payment (φ : H1)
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
    let U := finiteProtectedHLSlowVelocity φ hφ p s x₀ r L τ
    let F := finiteProtectedHLSlowHeight φ hφ p s x₀ r L
    let wt := finiteProtectedHLGibbsWeight ψ F χ temp τ
    let ν := (L^3)⁻¹
    let η := r^2/L
    let edge := Real.exp ((ψ τ x-F τ x)/temp)*χx
    let e := r^6*physicalKSHeightLinearTerm φ hφ (s+r^4*(L*τ))
      (x₀+r*(L*x)+p*((s+r^4*(L*τ))-s))
    wt x*(temp*η*(deriv U x)^2-e*((U x-m)^2-V)/2-
      (psix x-U x)*finiteProtectedHLEntropyStress U ν η m x)≤
      5*eps*temp*ν*wt x*(iteratedDeriv 2 U x)^2+
      ((ν/temp^3)*finiteProtectedHLFourthCostCoefficient B C eps+4*η/temp)*
        wt x*(D^2+(U x-m)^4+V^2)+
      (temp*η^2/(4*eps*ν))*wt x*(U x-m)^2+
      finiteProtectedHLPressureBoundary U wt psix x m V D ν η eps temp edge := by
  intro U F wt ν η edge e
  obtain ⟨_,hWt⟩ := physicalKS_finiteProtectedHL_gibbs_weight_derivatives φ hφ
    (p := p) (x₀ := x₀) (temp := temp) hL ht ψ χ hψt hψx hχt hχx
  have hw : 0≤wt x := mul_nonneg (Real.exp_pos _).le hχ
  have hp := finiteProtectedHL_full_pressure_payment htemp
    (by dsimp [ν]; positivity : 0<ν) heps
    (by dsimp [η]; positivity : 0≤η) hV hw hphi hconc hv hDB hB hcurv
    ((finiteProtectedHLSlowVelocity_space_smooth φ hφ ht).of_le
      (by norm_num : (3 : ℕ∞ω)≤4)) hψxx hWt
  have he := physicalKS_finiteProtectedHL_central_residual_stress φ hφ
    (p := p) (x₀ := x₀) hL ht x m V (psix x)
  change -e*((U x-m)^2-V)/2-(psix x-U x)*finiteProtectedHLEntropyStress U ν η m x=
    ν*(((psix x-m)*(U x-m)-((U x-m)^2+V)/2)*iteratedDeriv 3 U x-
      (psix x-U x)*deriv U x*iteratedDeriv 2 U x)+
    η*((psix x-m)*(U x-m)-((U x-m)^2+V)/2)*deriv U x at he
  dsimp only at hp
  have hleft : temp*η*(deriv U x)^2-e*((U x-m)^2-V)/2-
      (psix x-U x)*finiteProtectedHLEntropyStress U ν η m x=
    ν*(((psix x-m)*(U x-m)-((U x-m)^2+V)/2)*iteratedDeriv 3 U x-
      (psix x-U x)*deriv U x*iteratedDeriv 2 U x)+
    temp*η*(deriv U x)^2+
    η*((psix x-m)*(U x-m)-((U x-m)^2+V)/2)*deriv U x := by linarith only [he]
  rw [hleft]
  exact hp


end KS.Stability
