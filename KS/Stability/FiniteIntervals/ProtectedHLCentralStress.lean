import KS.Stability.FiniteIntervals.ProtectedHLGibbsWeight

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

/-- The actual HJ residual and the complete central stress combine into
P0 with its essential -V/2 term. V is to be the same weighted variance. -/
theorem physicalKS_finiteProtectedHL_central_residual_stress (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) {p s x₀ r L τ : ℝ}
    (hL : 0<L) (ht : 0<s+r^4*(L*τ)) (x m V ψx : ℝ) :
    let U := finiteProtectedHLSlowVelocity φ hφ p s x₀ r L τ
    let P0 := (ψx-m)*(U x-m)-((U x-m)^2+V)/2;
    -(r^6*physicalKSHeightLinearTerm φ hφ (s+r^4*(L*τ))
        (x₀+r*(L*x)+p*((s+r^4*(L*τ))-s)))*((U x-m)^2-V)/2-
      (ψx-U x)*finiteProtectedHLEntropyStress U ((L^3)⁻¹) (r^2/L) m x=
      (L^3)⁻¹*(P0*iteratedDeriv 3 U x-(ψx-U x)*deriv U x*iteratedDeriv 2 U x)+
        (r^2/L)*P0*deriv U x := by
  dsimp only
  have he := finiteProtectedHLSlowHeight_linear_residual φ hφ
    (p := p) (x₀ := x₀) hL ht x
  dsimp only at he
  rw [←he]
  unfold finiteProtectedHLEntropyStress
  ring

/-- Exact first spatial integration-by-parts identity for the complete
anti-diffusive pair. The cutoff derivative is an explicit ring term. -/
theorem finiteProtectedHL_antidiffusive_pair {u wt : ℝ → ℝ}
    {x m V ψx η temp edge : ℝ} (htemp : temp≠0)
    (hc : ContDiff ℝ 2 u)
    (hwt : HasDerivAt wt (wt x*(ψx-u x)/temp+edge) x) :
    wt x*(temp*η*(deriv u x)^2+
        η*((ψx-m)*(u x-m)-((u x-m)^2+V)/2)*deriv u x)=
      -temp*η*wt x*(u x-m)*iteratedDeriv 2 u x+
      (η/2)*wt x*((u x-m)^2-V)*deriv u x+
      temp*η*deriv (fun y => wt y*((u y-m)*deriv u y)) x-
      temp*η*edge*(u x-m)*deriv u x := by
  have hu := (hc.differentiable (by norm_num) x).hasDerivAt
  have hd : HasDerivAt (deriv u) (iteratedDeriv 2 u x) x := by
    have h := (hc.differentiable_iteratedDeriv 1 (by norm_num) x).hasDerivAt
    simpa only [iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero] using h
  have hh := (hwt.fun_mul ((hu.sub_const m).fun_mul hd)).deriv
  rw [hh]
  field_simp [htemp]; ring

/-- Exact first spatial integration-by-parts identity for the complete
fourth-order central pair. No favorable piece is isolated from its
weight, curvature or cutoff companions. -/
theorem finiteProtectedHL_fourth_order_pair {u wt psix : ℝ → ℝ}
    {x m V ν temp psixx edge : ℝ} (htemp : temp≠0)
    (hc : ContDiff ℝ 3 u) (hψ : HasDerivAt psix psixx x)
    (hwt : HasDerivAt wt (wt x*(psix x-u x)/temp+edge) x) :
    let P0 := fun y => (psix y-m)*(u y-m)-((u y-m)^2+V)/2
    ν*wt x*(P0 x*iteratedDeriv 3 u x-(psix x-u x)*deriv u x*iteratedDeriv 2 u x)=
      ν*deriv (fun y => wt y*(P0 y*iteratedDeriv 2 u y)) x-
      ν*wt x*(psixx*(u x-m)*iteratedDeriv 2 u x+
        2*(psix x-u x)*deriv u x*iteratedDeriv 2 u x+
        (psix x-u x)*P0 x*iteratedDeriv 2 u x/temp)-
      ν*edge*P0 x*iteratedDeriv 2 u x := by
  intro P0
  have hu := (hc.differentiable (by norm_num) x).hasDerivAt
  have hv := hu.sub_const m
  have hP := ((hψ.sub_const m).fun_mul hv).fun_sub (((hv.fun_pow 2).add_const V).div_const (2 : ℝ))
  have hd : HasDerivAt (iteratedDeriv 2 u) (iteratedDeriv 3 u x) x := by
    have h := (hc.differentiable_iteratedDeriv 2 (by norm_num) x).hasDerivAt
    simpa only [iteratedDeriv_succ] using h
  have hh := (hwt.fun_mul (hP.fun_mul hd)).deriv
  change deriv (fun y => wt y*(P0 y*iteratedDeriv 2 u y)) x=_ at hh
  rw [hh]
  dsimp only [P0]
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp [htemp]; ring


end KS.Stability
