import KS.Stability.FiniteIntervals.ProtectedHLSlowHeight
import KS.Stability.FiniteIntervals.ProtectedHLWeightedSource

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

/-- Compact Gibbs test; the cutoff derivatives are retained explicitly. -/
noncomputable def finiteProtectedHLGibbsWeight (ψ H χ : ℝ → ℝ → ℝ)
    (temp t x : ℝ) : ℝ := Real.exp ((ψ t x-H t x)/temp)*χ t x

theorem physicalKS_finiteProtectedHL_gibbs_weight_derivatives (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) {p s x₀ r L τ x temp ψt ψx χt χx : ℝ}
    (hL : 0<L) (ht : 0<s+r^4*(L*τ)) (ψ χ : ℝ → ℝ → ℝ)
    (hψt : HasDerivAt (fun t => ψ t x) ψt τ)
    (hψx : HasDerivAt (ψ τ) ψx x)
    (hχt : HasDerivAt (fun t => χ t x) χt τ)
    (hχx : HasDerivAt (χ τ) χx x) :
    let U := finiteProtectedHLSlowVelocity φ hφ p s x₀ r L τ
    let H := finiteProtectedHLSlowHeight φ hφ p s x₀ r L
    let wt := finiteProtectedHLGibbsWeight ψ H χ temp
    (HasDerivAt (fun t => wt t x)
      (wt τ x*(ψt+(U x)^2/2+(L^3)⁻¹*iteratedDeriv 3 U x+(r^2/L)*deriv U x)/temp+
        Real.exp ((ψ τ x-H τ x)/temp)*χt) τ) ∧
    (HasDerivAt (wt τ)
      (wt τ x*(ψx-U x)/temp+Real.exp ((ψ τ x-H τ x)/temp)*χx) x) := by
  dsimp only
  have hHt := hasDerivAt_finiteProtectedHLSlowHeight_time φ hφ
    (p := p) (x₀ := x₀) hL ht x
  have hHx := hasDerivAt_finiteProtectedHLSlowHeight_space φ hφ
    (p := p) (x₀ := x₀) hL ht x
  constructor
  · have hh := (((hψt.fun_sub hHt).div_const temp).exp).fun_mul hχt
    convert hh using 1
    · funext t
      simp only [finiteProtectedHLGibbsWeight]
    · simp only [finiteProtectedHLGibbsWeight]
      ring
  · have hh := (((hψx.fun_sub hHx).div_const temp).exp).fun_mul hχx
    convert hh using 1
    · funext y
      simp only [finiteProtectedHLGibbsWeight]
    · simp only [finiteProtectedHLGibbsWeight]
      ring

/-- Pointwise same-height/same-slope Gibbs entropy identity. Both cutoff
derivatives remain in the formula, ready for the actual ring payment. -/
theorem physicalKS_finiteProtectedHL_gibbs_entropy_source (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) {p s x₀ r L τ x temp ψt ψx χt χx : ℝ}
    (hL : 0<L) (ht : 0<s+r^4*(L*τ)) (m : ℝ) (ψ χ : ℝ → ℝ → ℝ)
    (hψt : HasDerivAt (fun t => ψ t x) ψt τ)
    (hψx : HasDerivAt (ψ τ) ψx x)
    (hχt : HasDerivAt (fun t => χ t x) χt τ)
    (hχx : HasDerivAt (χ τ) χx x) :
    let U := finiteProtectedHLSlowVelocity φ hφ p s x₀ r L
    let H := finiteProtectedHLSlowHeight φ hφ p s x₀ r L
    let wt := finiteProtectedHLGibbsWeight ψ H χ temp
    deriv (fun t => wt t x*((U t x-m)^2/2)) τ+
      deriv (fun y => wt τ y*(finiteProtectedHLEntropyFlux (U τ y) m-
        finiteProtectedHLEntropyStress (U τ) ((L^3)⁻¹) (r^2/L) m y)) x=
      wt τ x*(-(L^3)⁻¹*(iteratedDeriv 2 (U τ) x)^2+(r^2/L)*(deriv (U τ) x)^2)+
      (wt τ x*(ψt+(U τ x)^2/2+(L^3)⁻¹*iteratedDeriv 3 (U τ) x+
          (r^2/L)*deriv (U τ) x)/temp+Real.exp ((ψ τ x-H τ x)/temp)*χt)*((U τ x-m)^2/2)+
      (wt τ x*(ψx-U τ x)/temp+Real.exp ((ψ τ x-H τ x)/temp)*χx)*
        (finiteProtectedHLEntropyFlux (U τ x) m-
          finiteProtectedHLEntropyStress (U τ) ((L^3)⁻¹) (r^2/L) m x) := by
  obtain ⟨hwtt,hwtx⟩ := physicalKS_finiteProtectedHL_gibbs_weight_derivatives φ hφ
    (p := p) (x₀ := x₀) (temp := temp) hL ht ψ χ hψt hψx hχt hχx
  exact physicalKS_finiteProtectedHL_weighted_slow_entropy_source φ hφ hL ht x m
    (finiteProtectedHLGibbsWeight ψ (finiteProtectedHLSlowHeight φ hφ p s x₀ r L) χ temp)
    hwtt hwtx


end KS.Stability
