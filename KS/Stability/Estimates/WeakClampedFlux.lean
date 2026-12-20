import KS.Stability.PhysicalSpace.ConjugationForm

open Set Filter MeasureTheory
open scoped ContDiff

namespace KS.Stability

/-- Weak spatial identity on the complete cell. The first derivative of the
test only needs local absolute continuity. The resulting flux belongs to L¹. -/
theorem weak_clamped_flux (w R : ℝ → ℝ) (hw : ContDiff ℝ 4 w)
    (a b : ℝ) (hR : Differentiable ℝ R) (hRac : AbsolutelyContinuousOnInterval R a b)
    (hPac : AbsolutelyContinuousOnInterval (deriv R) a b)
    (ha : R a = 0) (hb : R b = 0) (ha₁ : deriv R a = 0) (hb₁ : deriv R b = 0) :
    let P := deriv R
    let D := deriv P
    let W := fun n => iteratedDeriv n w
    let g := fun x => -D x*(w x*D x+2*W 1 x*P x+W 2 x*R x)+P x*(w x*P x+W 1 x*R x)
    let j := fun x => -w x*(D x)^2+(w x+2*W 2 x)*(P x)^2-(W 4 x+W 2 x)*(R x)^2/2
    IntervalIntegrable (fun x => g x-j x) volume a b ∧ (∫ x in a..b, g x-j x) = 0 := by
  let P := deriv R
  let D := deriv P
  let W := fun n => iteratedDeriv n w
  let f := fun x => -W 1 x*(P x)^2-W 2 x*R x*P x+(W 3 x+W 1 x)*(R x)^2/2
  let g := fun x => -D x*(w x*D x+2*W 1 x*P x+W 2 x*R x)+P x*(w x*P x+W 1 x*R x)
  let j := fun x => -w x*(D x)^2+(w x+2*W 2 x)*(P x)^2-(W 4 x+W 2 x)*(R x)^2/2
  have hc (n : ℕ) (hn : n ≤ 3) : ContDiff ℝ 1 (W n) := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨hw.differentiable_iteratedDeriv n (by exact_mod_cast (show n < 4 by omega)),?_⟩
    change Continuous (deriv (iteratedDeriv n w))
    rw [← iteratedDeriv_succ]
    exact hw.continuous_iteratedDeriv (n+1) (by exact_mod_cast (show n+1 ≤ 4 by omega))
  have hwac (n : ℕ) (hn : n ≤ 3) := (hc n hn).contDiffOn.absolutelyContinuousOnInterval (a := a) (b := b)
  have fAC : AbsolutelyContinuousOnInterval f a b := by
    have H := (((hwac 1 (by decide)).neg.fun_mul (hPac.fun_mul hPac)).sub
      (((hwac 2 (by decide)).fun_mul hRac).fun_mul hPac)).add
      ((((hwac 3 (by decide)).add (hwac 1 (by decide))).fun_mul (hRac.fun_mul hRac)).fun_mul
        (LipschitzWith.const (α := ℝ) ((2 : ℝ)⁻¹)).lipschitzOnWith.absolutelyContinuousOnInterval)
    simpa only [f,P,sq,div_eq_mul_inv,Pi.add_def,Pi.sub_def,Pi.neg_def] using H
  have hd (n : ℕ) (hn : n < 4) (x : ℝ) : HasDerivAt (W n) (W (n+1) x) x := by
    dsimp only [W]; rw [iteratedDeriv_succ]; exact (hw.differentiable_iteratedDeriv n (by exact_mod_cast hn) x).hasDerivAt
  have he : ∀ᵐ x ∂volume, x ∈ uIoc a b → deriv f x = g x-j x := by
    filter_upwards [hPac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with x hx
    intro hI
    have hp := hx
    have hP : DifferentiableAt ℝ P x := by
      exact hp (mem_Icc_of_Ioc hI)
    have h₀ := (hR x).hasDerivAt
    have h₁ := hP.hasDerivAt
    have H := ((((hd 1 (by decide) x).neg.fun_mul (h₁.pow 2)).sub
      (((hd 2 (by decide) x).fun_mul h₀).fun_mul h₁)).add
      ((((hd 3 (by decide) x).add (hd 1 (by decide) x)).fun_mul (h₀.pow 2)).div_const 2)).deriv
    change deriv f x = _
    apply H.trans
    dsimp only [g,j,W,P,D,Pi.neg_apply,Pi.add_apply,Pi.pow_apply]
    ring
  have hI := fAC.intervalIntegrable_deriv.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 he)
  refine ⟨hI,?_⟩
  have H := (intervalIntegral.integral_congr_ae he).symm.trans fAC.integral_deriv_eq_sub
  simpa only [f,P,ha,hb,ha₁,hb₁,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,sub_zero,add_zero,zero_div] using H

end KS.Stability
