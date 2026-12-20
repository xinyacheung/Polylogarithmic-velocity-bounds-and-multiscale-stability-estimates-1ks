import KS.Stability.PhysicalSpace.ConjugationForm

open Set Filter MeasureTheory
open scoped ContDiff

namespace KS.Stability

/-- Exact pure-background part of the local form in source 8470. The calculation
is on the whole clamped interval; no trace is discarded at an internal core edge. -/
theorem clamped_weight_form (w R U : ℝ → ℝ)
    (hw : ContDiff ℝ 4 w) (hR : ContDiff ℝ 4 R) (hU : ContDiff ℝ 1 U)
    (a b : ℝ) (ha : R a = 0) (hb : R b = 0) (ha₁ : deriv R a = 0) (hb₁ : deriv R b = 0) :
    (∫ x in a..b, w x*R x*(-iteratedDeriv 4 R x-iteratedDeriv 2 R x-U x*deriv R x)) =
    ∫ x in a..b, -w x*(iteratedDeriv 2 R x)^2+(w x+2*iteratedDeriv 2 w x)*(deriv R x)^2 +
      (deriv (w*U) x-iteratedDeriv 4 w x-iteratedDeriv 2 w x)*(R x)^2/2 := by
  let W := fun n => iteratedDeriv n w
  let V := fun n => iteratedDeriv n R
  let f := fun x => -w x*R x*V 3 x+(W 1 x*R x+w x*V 1 x)*V 2 x -
    W 1 x*(V 1 x)^2 - W 2 x*R x*V 1 x + W 3 x*(R x)^2/2 -
    w x*R x*V 1 x + W 1 x*(R x)^2/2 - w x*U x*(R x)^2/2
  let g := fun x => w x*R x*(-V 4 x-V 2 x-U x*deriv R x)
  let j := fun x => -w x*(V 2 x)^2+(w x+2*W 2 x)*(deriv R x)^2 +
    (deriv (w*U) x-W 4 x-W 2 x)*(R x)^2/2
  have hd {F : ℝ → ℝ} (h : ContDiff ℝ 4 F) (n : ℕ) (hn : n < 4) (x : ℝ) :
      HasDerivAt (iteratedDeriv n F) (iteratedDeriv (n+1) F x) x := by
    rw [iteratedDeriv_succ]
    exact (h.differentiable_iteratedDeriv n (by exact_mod_cast hn) x).hasDerivAt
  have hflux (x : ℝ) : HasDerivAt f (g x-j x) x := by
    have w₀ := (hw.differentiable (by decide) x).hasDerivAt
    have r₀ := (hR.differentiable (by decide) x).hasDerivAt
    have u₀ := (hU.differentiable (by decide) x).hasDerivAt
    have w₁ := hd hw 1 (by decide) x
    have w₂ := hd hw 2 (by decide) x
    have w₃ := hd hw 3 (by decide) x
    have r₁ := hd hR 1 (by decide) x
    have r₂ := hd hR 2 (by decide) x
    have r₃ := hd hR 3 (by decide) x
    have H := ((((((((w₀.neg.fun_mul r₀).fun_mul r₃).add
      (((w₁.fun_mul r₀).add (w₀.fun_mul r₁)).fun_mul r₂)).sub
      (w₁.fun_mul (r₁.pow 2))).sub ((w₂.fun_mul r₀).fun_mul r₁)).add
      ((w₃.fun_mul (r₀.pow 2)).div_const 2)).sub ((w₀.fun_mul r₀).fun_mul r₁)).add
      ((w₁.fun_mul (r₀.pow 2)).div_const 2)).sub (((w₀.fun_mul u₀).fun_mul (r₀.pow 2)).div_const 2)
    apply H.congr_deriv
    dsimp only [g,j,W,V]
    rw [(w₀.mul u₀).deriv]
    simp only [iteratedDeriv_one,Pi.add_apply,Pi.neg_apply,Pi.pow_apply]
    ring
  have hc {F : ℝ → ℝ} (h : ContDiff ℝ 4 F) (n : ℕ) (hn : n ≤ 4) :
      Continuous (iteratedDeriv n F) := h.continuous_iteratedDeriv n (by exact_mod_cast hn)
  have hc₁ := hc hR 1 (by decide)
  rw [iteratedDeriv_one] at hc₁
  have hg : Continuous g := hw.continuous.mul hR.continuous |>.mul
    (((hc hR 4 (by decide)).neg.sub (hc hR 2 (by decide))).sub (hU.continuous.mul hc₁))

  have hwu : ContDiff ℝ 1 (w*U) := (hw.of_le (by decide)).mul hU
  have hj : Continuous j := (((hw.continuous.neg.mul ((hc hR 2 (by decide)).pow 2)).add
    ((hw.continuous.add (continuous_const.mul (hc hw 2 (by decide)))).mul (hc₁.pow 2)))).add
    ((((hwu.continuous_deriv (by decide)).sub (hc hw 4 (by decide))).sub (hc hw 2 (by decide))).mul
      (hR.continuous.pow 2) |>.div_const 2)
  have H : (∫ x in a..b, g x-j x) = f b-f a := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := f) (f' := fun x => g x-j x) (fun x _ => hflux x) ((hg.sub hj).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _) (hj.intervalIntegrable _ _)] at H
  have hz (x : ℝ) (h₀ : R x=0) (h₁ : deriv R x=0) : f x=0 := by
    simp [f,V,iteratedDeriv_one,h₀,h₁]
  rw [hz a ha ha₁,hz b hb hb₁,sub_self] at H
  exact sub_eq_zero.mp H

end KS.Stability
