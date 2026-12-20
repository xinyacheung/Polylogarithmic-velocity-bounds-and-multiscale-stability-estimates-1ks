import KS.Stability.FiniteIntervals.ProtectedHLMixedPayment

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

/-- Full fourth-order central pair, with a single total four-epsilon
dissipation budget. Every spatial divergence and cutoff term is retained.
The curvature term is paid, not discarded by its sign. -/
theorem finiteProtectedHL_fourth_order_pointwise_payment {u wt psix : ℝ → ℝ}
    {x m V D psixx ν eps temp edge : ℝ}
    (htemp : 0<temp) (hν : 0<ν) (heps : 0<eps)
    (hw : 0≤wt x) (hphi : |psix x-m|≤D) (hconc : psixx≤0)
    (hc : ContDiff ℝ 3 u) (hψ : HasDerivAt psix psixx x)
    (hwt : HasDerivAt wt (wt x*(psix x-u x)/temp+edge) x) :
    let P0 := fun y => (psix y-m)*(u y-m)-((u y-m)^2+V)/2
    let G := fun y => (u y-m)^3/3+D^2*(u y-m)
    let K := fun y => (u y-m)^4/12+D^2*(u y-m)^2/2
    let H := fun y => (psix y-m)*K y-(u y-m)^5/15-D^2*(u y-m)^3/3
    let c := 2*ν/(eps*temp)
    ν*wt x*(P0 x*iteratedDeriv 3 u x-(psix x-u x)*deriv u x*iteratedDeriv 2 u x)≤
      4*eps*temp*ν*wt x*(iteratedDeriv 2 u x)^2+
      (ν*psixx^2/(4*eps*temp))*wt x*(u x-m)^2+
      (ν/(4*eps*temp^3))*wt x*((psix x-u x)*P0 x)^2+
      (ν/(eps^3*temp^3))*wt x*(G x)^2+
      (c/temp^2)*wt x*|(psix x-u x)*H x|+
      ν*deriv (fun y => wt y*(P0 y*iteratedDeriv 2 u y)) x+
      c*deriv (fun y => wt y*(G y*deriv u y)) x-
      (c/temp)*deriv (fun y => wt y*H y) x-
      ν*edge*P0 x*iteratedDeriv 2 u x+
      (c/temp)*edge*H x-c*edge*G x*deriv u x := by
  intro P0 G K H c
  have hpair := finiteProtectedHL_fourth_order_pair htemp.ne' hc hψ hwt (m := m) (V := V) (ν := ν)
  change ν*wt x*(P0 x*iteratedDeriv 3 u x-(psix x-u x)*deriv u x*iteratedDeriv 2 u x)=
    ν*deriv (fun y => wt y*(P0 y*iteratedDeriv 2 u y)) x-
    ν*wt x*(psixx*(u x-m)*iteratedDeriv 2 u x+
      2*(psix x-u x)*deriv u x*iteratedDeriv 2 u x+
      (psix x-u x)*P0 x*iteratedDeriv 2 u x/temp)-
    ν*edge*P0 x*iteratedDeriv 2 u x at hpair
  have hm := finiteProtectedHL_mixed_pointwise_payment htemp hν heps hw hphi hconc
    (hc.of_le (by norm_num : (2 : ℕ∞ω)≤3)) hψ hwt
  change -2*ν*wt x*(psix x-u x)*deriv u x*iteratedDeriv 2 u x≤
    2*eps*temp*ν*wt x*(iteratedDeriv 2 u x)^2+
    (ν/(eps^3*temp^3))*wt x*(G x)^2+
    (c/temp^2)*wt x*|(psix x-u x)*H x|+
    c*deriv (fun y => wt y*(G y*deriv u y)) x-
    (c/temp)*deriv (fun y => wt y*H y) x+
    (c/temp)*edge*H x-c*edge*G x*deriv u x at hm
  have h₁ := mul_le_mul_of_nonneg_left
    (finiteProtectedHL_antidiffusive_young htemp hν heps
      (η := ν*psixx/temp) (v := u x-m) (z := iteratedDeriv 2 u x)) hw
  have h₁' : -ν*wt x*psixx*(u x-m)*iteratedDeriv 2 u x≤
      eps*temp*ν*wt x*(iteratedDeriv 2 u x)^2+
      (ν*psixx^2/(4*eps*temp))*wt x*(u x-m)^2 := by
    convert h₁ using 1 <;> field_simp [htemp.ne',hν.ne',heps.ne']
  have h₂ := mul_le_mul_of_nonneg_left
    (finiteProtectedHL_antidiffusive_young htemp hν heps
      (η := ν/temp^2) (v := (psix x-u x)*P0 x) (z := iteratedDeriv 2 u x)) hw
  have h₂' : -(ν/temp)*wt x*(psix x-u x)*P0 x*iteratedDeriv 2 u x≤
      eps*temp*ν*wt x*(iteratedDeriv 2 u x)^2+
      (ν/(4*eps*temp^3))*wt x*((psix x-u x)*P0 x)^2 := by
    convert h₂ using 1 <;> field_simp [htemp.ne',hν.ne',heps.ne']
  rw [hpair]
  simp only [div_eq_mul_inv] at hm h₁' h₂' ⊢
  nlinarith only [hm,h₁',h₂']


end KS.Stability
