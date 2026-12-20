import KS.Stability.FiniteIntervals.ProtectedHLFourthPrimitives

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

/-- Full mixed-gradient reduction for the actual concave cap geometry.
Only after retaining the complete second primitive do we use psixx<=0.
The two derivative fluxes and both cutoff fluxes remain explicit. -/
theorem finiteProtectedHL_mixed_pointwise_payment {u wt psix : ℝ → ℝ}
    {x m D psixx ν eps temp edge : ℝ}
    (htemp : 0<temp) (hν : 0<ν) (heps : 0<eps)
    (hw : 0≤wt x) (hphi : |psix x-m|≤D) (hconc : psixx≤0)
    (hc : ContDiff ℝ 2 u) (hψ : HasDerivAt psix psixx x)
    (hwt : HasDerivAt wt (wt x*(psix x-u x)/temp+edge) x) :
    let G := fun y => (u y-m)^3/3+D^2*(u y-m)
    let K := fun y => (u y-m)^4/12+D^2*(u y-m)^2/2
    let H := fun y => (psix y-m)*K y-(u y-m)^5/15-D^2*(u y-m)^3/3
    let c := 2*ν/(eps*temp);
    -2*ν*wt x*(psix x-u x)*deriv u x*iteratedDeriv 2 u x≤
      2*eps*temp*ν*wt x*(iteratedDeriv 2 u x)^2+
      (ν/(eps^3*temp^3))*wt x*(G x)^2+
      (c/temp^2)*wt x*|(psix x-u x)*H x|+
      c*deriv (fun y => wt y*(G y*deriv u y)) x-
      (c/temp)*deriv (fun y => wt y*H y) x+
      (c/temp)*edge*H x-c*edge*G x*deriv u x := by
  intro G K H c
  have hscalar := finiteProtectedHL_mixed_young heps htemp hphi
    (v := u x-m) (q := deriv u x) (z := iteratedDeriv 2 u x)
  have hscalarw := mul_le_mul_of_nonneg_left hscalar
    (show 0≤ν*wt x by positivity)
  have hM : -2*ν*wt x*(psix x-u x)*deriv u x*iteratedDeriv 2 u x≤
      eps*temp*ν*wt x*(iteratedDeriv 2 u x)^2+
      c*(wt x*((u x-m)^2+D^2)*(deriv u x)^2) := by
    convert hscalarw using 1 <;> (try simp only [c]) <;> field_simp [heps.ne',htemp.ne'] <;> ring
  have hfirst := finiteProtectedHL_mixed_first_primitive htemp.ne' hc hwt (m := m) (D := D)
  have hsecond := finiteProtectedHL_mixed_second_primitive htemp.ne'
    ((hc.differentiable (by norm_num) x).hasDerivAt) hψ hwt (m := m) (D := D)
  change wt x*((u x-m)^2+D^2)*(deriv u x)^2=
    deriv (fun y => wt y*(G y*deriv u y)) x-wt x*G x*iteratedDeriv 2 u x-
    wt x*(psix x-u x)*G x*deriv u x/temp-edge*G x*deriv u x at hfirst
  change wt x*(psix x-u x)*G x*deriv u x=
    deriv (fun y => wt y*H y) x-wt x*psixx*K x-
    wt x*(psix x-u x)*H x/temp-edge*H x at hsecond
  rw [hfirst,hsecond] at hM
  have hM' : -2*ν*wt x*(psix x-u x)*deriv u x*iteratedDeriv 2 u x≤
      eps*temp*ν*wt x*(iteratedDeriv 2 u x)^2-c*wt x*G x*iteratedDeriv 2 u x+
      (c/temp)*wt x*psixx*K x+(c/temp^2)*wt x*(psix x-u x)*H x+
      c*deriv (fun y => wt y*(G y*deriv u y)) x-
      (c/temp)*deriv (fun y => wt y*H y) x+
      (c/temp)*edge*H x-c*edge*G x*deriv u x := by
    convert hM using 1; field_simp [htemp.ne']; ring
  have hY := mul_le_mul_of_nonneg_left
    (finiteProtectedHL_antidiffusive_young htemp hν heps
      (η := 2*ν/(eps*temp^2)) (v := G x) (z := iteratedDeriv 2 u x)) hw
  have hY' : -c*wt x*G x*iteratedDeriv 2 u x≤
      eps*temp*ν*wt x*(iteratedDeriv 2 u x)^2+
      (ν/(eps^3*temp^3))*wt x*(G x)^2 := by
    convert hY using 1 <;> (try simp only [c]) <;>
      field_simp [heps.ne',hν.ne',htemp.ne']; ring
  have hc₀ : 0≤c := by dsimp [c]; positivity
  have hK : 0≤K x := by dsimp [K]; positivity
  have hcurve : (c/temp)*wt x*psixx*K x≤0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (show 0≤(c/temp)*wt x by positivity) hconc) hK
  have hH := mul_le_mul_of_nonneg_left (le_abs_self ((psix x-u x)*H x))
    (show 0≤(c/temp^2)*wt x by positivity)
  nlinarith only [hM',hY',hcurve,hH]


end KS.Stability
