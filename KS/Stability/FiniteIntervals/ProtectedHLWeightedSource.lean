import KS.Stability.FiniteIntervals.ProtectedHLSlowEntropySource
import KS.Stability.FiniteIntervals.ProtectedHLRectangleFlux

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

/-- Exact weighted divergence before integration. Only omega_t and omega_x
are needed: no hidden time derivative of the third spatial jet is used. -/
theorem finiteProtectedHL_weighted_entropy_source
    {U wt : ℝ → ℝ → ℝ} {t x ν η m wtt wtx : ℝ}
    (hc : ContDiff ℝ 4 (U t))
    (hpde : HasDerivAt (fun s => U s x)
      (-ν*iteratedDeriv 4 (U t) x-η*iteratedDeriv 2 (U t) x-U t x*deriv (U t) x) t)
    (hwtt : HasDerivAt (fun s => wt s x) wtt t)
    (hwtx : HasDerivAt (wt t) wtx x) :
    deriv (fun s => wt s x*((U s x-m)^2/2)) t+
      deriv (fun y => wt t y*(finiteProtectedHLEntropyFlux (U t y) m-
        finiteProtectedHLEntropyStress (U t) ν η m y)) x=
      wt t x*(-ν*(iteratedDeriv 2 (U t) x)^2+η*(deriv (U t) x)^2)+
      wtt*((U t x-m)^2/2)+
      wtx*(finiteProtectedHLEntropyFlux (U t x) m-
        finiteProtectedHLEntropyStress (U t) ν η m x) := by
  have hEt := ((hpde.sub_const m).fun_pow 2).div_const (2 : ℝ)
  have hE := hEt.differentiableAt.hasDerivAt
  have h₀ : DifferentiableAt ℝ (U t) x := hc.differentiable (by norm_num) x
  have h₁ : DifferentiableAt ℝ (deriv (U t)) x := by
    simpa only [iteratedDeriv_one] using hc.differentiable_iteratedDeriv 1 (by norm_num) x
  have h₂ := hc.differentiable_iteratedDeriv 2 (by norm_num) x
  have h₃ := hc.differentiable_iteratedDeriv 3 (by norm_num) x
  have hF : DifferentiableAt ℝ (fun y => finiteProtectedHLEntropyFlux (U t y) m) x := by
    unfold finiteProtectedHLEntropyFlux
    fun_prop
  have hJ : DifferentiableAt ℝ (finiteProtectedHLEntropyStress (U t) ν η m) x := by
    unfold finiteProtectedHLEntropyStress
    fun_prop
  have hT := (hwtt.fun_mul hE).deriv
  have hX := (hwtx.fun_mul (hF.hasDerivAt.fun_sub hJ.hasDerivAt)).deriv
  rw [hT,hX]
  have hS := finiteProtectedHL_entropy_source hc hpde (m := m)
  have hSwt := congrArg (fun z : ℝ => wt t x*z) hS
  nlinarith only [hSwt]

/-- The same identity on the actual long KS window; no free surrogate
background or loss of the physical anti-diffusive coefficient. -/
theorem physicalKS_finiteProtectedHL_weighted_slow_entropy_source (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) {p s x₀ r L τ : ℝ}
    (hL : 0<L) (ht : 0<s+r^4*(L*τ)) (x m : ℝ)
    (wt : ℝ → ℝ → ℝ) {wtt wtx : ℝ}
    (hwtt : HasDerivAt (fun t => wt t x) wtt τ)
    (hwtx : HasDerivAt (wt τ) wtx x) :
    let U := finiteProtectedHLSlowVelocity φ hφ p s x₀ r L
    deriv (fun t => wt t x*((U t x-m)^2/2)) τ+
      deriv (fun y => wt τ y*(finiteProtectedHLEntropyFlux (U τ y) m-
        finiteProtectedHLEntropyStress (U τ) ((L^3)⁻¹) (r^2/L) m y)) x=
      wt τ x*(-(L^3)⁻¹*(iteratedDeriv 2 (U τ) x)^2+(r^2/L)*(deriv (U τ) x)^2)+
      wtt*((U τ x-m)^2/2)+
      wtx*(finiteProtectedHLEntropyFlux (U τ x) m-
        finiteProtectedHLEntropyStress (U τ) ((L^3)⁻¹) (r^2/L) m x) := by
  exact finiteProtectedHL_weighted_entropy_source
    (finiteProtectedHLSlowVelocity_space_smooth φ hφ ht)
    (hasDerivAt_finiteProtectedHLSlowVelocity_PDE φ hφ hL ht x) hwtt hwtx


end KS.Stability
