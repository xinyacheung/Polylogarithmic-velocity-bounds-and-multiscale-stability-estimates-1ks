import KS.Stability.FiniteIntervals.ProtectedHLActualPressurePayment

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

theorem finiteProtectedHL_mean_residual_costs {sigma phi v D B : ℝ}
    (hsigma : |sigma|≤1) (hv : |v|≤2) (hphi : |phi|≤D) (hDB : D≤B) :
    (sigma*D*(phi-v))^2≤2*(B^2+4)*D^2 ∧
      sigma*D*(phi-v)*v≤3*D^2+v^4 := by
  have hD : 0≤D := (abs_nonneg phi).trans hphi
  have hsigma₂ : sigma^2≤1 := by
    have h := pow_le_pow_left₀ (abs_nonneg sigma) hsigma 2
    simpa only [sq_abs,one_pow] using h
  have hv₂ : v^2≤4 := by
    have h := pow_le_pow_left₀ (abs_nonneg v) hv 2
    norm_num only [sq_abs] at h
    exact h
  have hphi₂ : phi^2≤D^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg phi) hphi 2
    simpa only [sq_abs] using h
  have hD₂ : D^2≤B^2 := pow_le_pow_left₀ hD hDB 2
  have hdiff : (phi-v)^2≤2*(B^2+4) := by
    nlinarith only [sq_nonneg (phi+v),hphi₂,hD₂,hv₂]
  have hp := mul_le_mul hsigma₂ hdiff (sq_nonneg (phi-v)) (by norm_num : (0 : ℝ)≤1)
  have hpD := mul_le_mul_of_nonneg_right hp (sq_nonneg D)
  have htr : |D*(phi-v)*v|≤D*(D+|v|)*|v| := by
    rw [abs_mul,abs_mul,abs_of_nonneg hD]
    have hd : |phi-v|≤D+|v| := (abs_sub phi v).trans (add_le_add hphi (le_refl |v|))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hD) (abs_nonneg v)
  have hDv := mul_le_mul_of_nonneg_left hv (sq_nonneg D)
  have hcoarse : |D*(phi-v)*v|≤3*D^2+v^4 := by
    have habs : |v|^2=v^2 := sq_abs v
    have he : D*(D+|v|)*|v|=D^2*|v|+D*v^2 := by nlinarith only [congrArg (fun z : ℝ => D*z) habs]
    nlinarith only [htr,hDv,he,sq_nonneg (D-v^2),sq_nonneg D,sq_nonneg (v^2)]
  have hsg := mul_le_mul hsigma hcoarse (abs_nonneg (D*(phi-v)*v)) (by norm_num : (0 : ℝ)≤1)
  constructor
  · nlinarith only [hpD]
  · calc
      _ ≤ |sigma*D*(phi-v)*v| := le_abs_self _
      _ = |sigma| * |D*(phi-v)*v| := by rw [←abs_mul]; congr 1; ring
      _ ≤ _ := by simpa only [one_mul] using hsg

/-- Signed residual test. Keeping sigma constant allows either sign of
the final averaged e, without estimating absolute derivatives. -/
theorem finiteProtectedHL_mean_residual_payment {u wt : ℝ → ℝ}
    {x m D B psix ν η eps temp edge sigma : ℝ}
    (htemp : 0<temp) (hν : 0<ν) (heps : 0<eps) (hη : 0≤η)
    (hw : 0≤wt x) (hsigma : |sigma|≤1)
    (hv : |u x-m|≤2) (hphi : |psix-m|≤D) (hDB : D≤B)
    (hc : ContDiff ℝ 3 u)
    (hwt : HasDerivAt wt (wt x*(psix-u x)/temp+edge) x) :
    sigma*D*wt x*(-ν*iteratedDeriv 3 u x-η*deriv u x)≤
      eps*temp*ν*wt x*(iteratedDeriv 2 u x)^2+
      (ν/temp^3)*(2*(B^2+4)/(4*eps))*wt x*D^2+
      (η/temp)*wt x*(3*D^2+(u x-m)^4)-
      ν*sigma*D*deriv (fun y => wt y*iteratedDeriv 2 u y) x-
      η*sigma*D*deriv (fun y => wt y*(u y-m)) x+
      ν*sigma*D*edge*iteratedDeriv 2 u x+η*sigma*D*edge*(u x-m) := by
  have hu := (hc.differentiable (by norm_num) x).hasDerivAt
  have hu₂ : HasDerivAt (iteratedDeriv 2 u) (iteratedDeriv 3 u x) x := by
    have h := (hc.differentiable_iteratedDeriv 2 (by norm_num) x).hasDerivAt
    simpa only [iteratedDeriv_succ] using h
  have hj₂ := (hwt.fun_mul hu₂).deriv
  have hj₀ := (hwt.fun_mul (hu.sub_const m)).deriv
  have hp : sigma*D*wt x*(-ν*iteratedDeriv 3 u x-η*deriv u x)=
      (ν/temp)*wt x*(sigma*D*(psix-u x))*iteratedDeriv 2 u x+
      (η/temp)*wt x*(sigma*D*(psix-u x)*(u x-m))-
      ν*sigma*D*deriv (fun y => wt y*iteratedDeriv 2 u y) x-
      η*sigma*D*deriv (fun y => wt y*(u y-m)) x+
      ν*sigma*D*edge*iteratedDeriv 2 u x+η*sigma*D*edge*(u x-m) := by
    rw [hj₂,hj₀]
    field_simp [htemp.ne']; ring
  obtain ⟨hc₁,hc₂⟩ := finiteProtectedHL_mean_residual_costs hsigma hv hphi hDB
  have heq : (psix-m)-(u x-m)=psix-u x := by ring
  rw [heq] at hc₁ hc₂
  have hy := mul_le_mul_of_nonneg_left
    (finiteProtectedHL_antidiffusive_young htemp hν heps
      (η := -ν/temp^2) (v := sigma*D*(psix-u x)) (z := iteratedDeriv 2 u x)) hw
  have hy' : (ν/temp)*wt x*(sigma*D*(psix-u x))*iteratedDeriv 2 u x≤
      eps*temp*ν*wt x*(iteratedDeriv 2 u x)^2+
      (ν/(4*eps*temp^3))*wt x*(sigma*D*(psix-u x))^2 := by
    convert hy using 1 <;> field_simp [htemp.ne',hν.ne',heps.ne']
  have hb₁ := mul_le_mul_of_nonneg_left hc₁
    (show 0≤(ν/(4*eps*temp^3))*wt x by positivity)
  have hb₂ := mul_le_mul_of_nonneg_left hc₂
    (show 0≤(η/temp)*wt x by positivity)
  rw [hp]
  simp only [div_eq_mul_inv,mul_inv_rev] at hy' hb₁ hb₂ ⊢
  nlinarith only [hy',hb₁,hb₂]


end KS.Stability
