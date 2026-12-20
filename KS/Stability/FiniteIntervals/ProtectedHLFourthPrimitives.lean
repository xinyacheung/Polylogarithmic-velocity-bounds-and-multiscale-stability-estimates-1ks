import KS.Stability.FiniteIntervals.ProtectedHLPhysicalAntiPayment

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

/-- First primitive for the mixed u_x u_xx slot, with the original
Gibbs derivative and its full cutoff companion. -/
theorem finiteProtectedHL_mixed_first_primitive {u wt : ℝ → ℝ}
    {x m D ψx temp edge : ℝ} (htemp : temp≠0) (hc : ContDiff ℝ 2 u)
    (hwt : HasDerivAt wt (wt x*(ψx-u x)/temp+edge) x) :
    let G := fun y => (u y-m)^3/3+D^2*(u y-m)
    wt x*((u x-m)^2+D^2)*(deriv u x)^2=
      deriv (fun y => wt y*(G y*deriv u y)) x-
      wt x*G x*iteratedDeriv 2 u x-
      wt x*(ψx-u x)*G x*deriv u x/temp-edge*G x*deriv u x := by
  intro G
  have hu := (hc.differentiable (by norm_num) x).hasDerivAt
  have hv := hu.sub_const m
  have hG : HasDerivAt G (((u x-m)^2+D^2)*deriv u x) x := by
    have hh := ((hv.fun_pow 3).div_const (3 : ℝ)).fun_add (hv.const_mul (D^2))
    apply hh.congr_deriv
    norm_num
    ring
  have hd : HasDerivAt (deriv u) (iteratedDeriv 2 u x) x := by
    have h := (hc.differentiable_iteratedDeriv 1 (by norm_num) x).hasDerivAt
    simpa only [iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero] using h
  rw [(hwt.fun_mul (hG.fun_mul hd)).deriv]
  field_simp [htemp]; ring

/-- Second primitive. The psixx*K term is retained with its actual sign;
the proof does not declare it favorable by convexity. -/
theorem finiteProtectedHL_mixed_second_primitive {u wt psix : ℝ → ℝ}
    {x m D psixx temp edge : ℝ} (htemp : temp≠0)
    (hu : HasDerivAt u (deriv u x) x) (hψ : HasDerivAt psix psixx x)
    (hwt : HasDerivAt wt (wt x*(psix x-u x)/temp+edge) x) :
    let G := fun y => (u y-m)^3/3+D^2*(u y-m)
    let K := fun y => (u y-m)^4/12+D^2*(u y-m)^2/2
    let H := fun y => (psix y-m)*K y-(u y-m)^5/15-D^2*(u y-m)^3/3
    wt x*(psix x-u x)*G x*deriv u x=
      deriv (fun y => wt y*H y) x-wt x*psixx*K x-
      wt x*(psix x-u x)*H x/temp-edge*H x := by
  intro G K H
  have hv := hu.sub_const m
  have hK := ((hv.fun_pow 4).div_const (12 : ℝ)).fun_add
    (((hv.fun_pow 2).const_mul (D^2)).div_const (2 : ℝ))
  have hH : HasDerivAt H (psixx*K x+(psix x-u x)*G x*deriv u x) x := by
    have hh := ((((hψ.sub_const m).fun_mul hK).fun_sub
      ((hv.fun_pow 5).div_const (15 : ℝ))).fun_sub
      (((hv.fun_pow 3).const_mul (D^2)).div_const (3 : ℝ)))
    apply hh.congr_deriv
    dsimp only [G,K]
    norm_num
    ring
  rw [(hwt.fun_mul hH).deriv]
  field_simp [htemp]; ring

/-- The first mixed-slot Young estimate spends only the specified
fraction of the same fourth-order graph. -/
theorem finiteProtectedHL_mixed_young {phi v z q eps temp : ℝ}
    (heps : 0<eps) (htemp : 0<temp) {D : ℝ} (hphi : |phi|≤D) :
    -2*(phi-v)*q*z≤eps*temp*z^2+(2/(eps*temp))*(D^2+v^2)*q^2 := by
  have hphi₂ : phi^2≤D^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg phi) hphi 2
    simpa only [sq_abs] using h
  have hdiff : 0≤2*(D^2+v^2)-(phi-v)^2 := by
    nlinarith only [hphi₂,sq_nonneg (phi+v)]
  apply (mul_le_mul_iff_right₀ (show 0<eps*temp by positivity)).mp
  field_simp [heps.ne',htemp.ne']
  nlinarith only [sq_nonneg (eps*temp*z+(phi-v)*q),mul_nonneg hdiff (sq_nonneg q)]


end KS.Stability
