import KS.Stability.PhysicalSpace.FlankPotentialSplit
import KS.Stability.Estimates.WeakClampedFlux

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

/-- Weak pure-reference form on a complete clamped cell, with the
actual sampled time term and the actual physical drift. The tested
function and its first derivative need only the stated weak traces. -/
theorem physicalTwoFlankWeight_weak_clamped_form (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (r : ℝ) (hr : 0 < r)
    {K : ℝ} (hK : 0 < K) (r₀ r₁ : ℝ) {t : ℝ} (ht : 0 < t)
    (a b : ℝ) (P : ℝ → ℝ) (hP : Differentiable ℝ P)
    (hPac : AbsolutelyContinuousOnInterval P a b)
    (hDac : AbsolutelyContinuousOnInterval (deriv P) a b)
    (ha : P a = 0) (hb : P b = 0) (hDa : deriv P a = 0) (hDb : deriv P b = 0) :
    let U := physicalKSHeightSlope φ hφ t
    let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t
    let wt := fun x => deriv (fun s => physicalTwoFlankWeight φ hφ r hr K r₀ r₁ s x) t
    let V := fun x => iteratedDeriv 4 w x+iteratedDeriv 2 w x-deriv (w*U) x-wt x
    let D := deriv P
    let Q := deriv D
    let W := fun j => iteratedDeriv j w
    let g := fun x => -Q x*(w x*Q x+2*W 1 x*D x+W 2 x*P x)+
      D x*(w x*D x+W 1 x*P x) - U x*w x*P x*D x+wt x*(P x)^2/2
    let J := fun x => -w x*(Q x)^2 +(w x+2*W 2 x)*(D x)^2 - V x*(P x)^2/2
    IntervalIntegrable (fun x => g x-J x) volume a b ∧ (∫ x in a..b, g x-J x) = 0 := by
  dsimp only
  let U := physicalKSHeightSlope φ hφ t
  let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t
  let D := deriv P
  let Q := deriv D
  let W := fun j => iteratedDeriv j w
  let g := fun x => -Q x*(w x*Q x+2*W 1 x*D x+W 2 x*P x)+D x*(w x*D x+W 1 x*P x)
  let J := fun x => -w x*(Q x)^2+(w x+2*W 2 x)*(D x)^2-(W 4 x+W 2 x)*(P x)^2/2
  let wt := fun x => deriv (fun s => physicalTwoFlankWeight φ hφ r hr K r₀ r₁ s x) t
  let V := fun x => W 4 x+W 2 x-deriv (w*U) x-wt x
  let f := fun x => -(w x*U x)*(P x)^2/2
  have hw := physicalTwoFlankWeight_space_contDiff_four φ hφ r hr hK r₀ r₁ ht
  have hU := physicalKSHeightSlope_space_contDiff_four φ hφ ht
  have hwu : ContDiff ℝ 1 (w*U) := (hw.mul hU).of_le (by norm_num)
  have fAC : AbsolutelyContinuousOnInterval f a b := by
    have H := (((hwu.contDiffOn.absolutelyContinuousOnInterval (a := a) (b := b)).neg).fun_mul
      (hPac.fun_mul hPac)).fun_mul
      (LipschitzWith.const (α := ℝ) ((2 : ℝ)⁻¹)).lipschitzOnWith.absolutelyContinuousOnInterval
    simpa only [f,sq,div_eq_mul_inv,Pi.mul_apply,Pi.neg_apply] using H
  have hf (x : ℝ) : deriv f x = -U x*w x*P x*D x-deriv (w*U) x*(P x)^2/2 := by
    have H := ((((hwu.differentiable (by norm_num) x).hasDerivAt).neg.fun_mul
      ((hP x).hasDerivAt.pow 2)).div_const 2).deriv
    change deriv f x = _
    apply H.trans
    dsimp only [D,Pi.mul_apply,Pi.neg_apply,Pi.pow_apply]
    ring
  obtain ⟨hi,hj⟩ := weak_clamped_flux w P hw a b hP hPac hDac ha hb hDa hDb
  change IntervalIntegrable (fun x => g x-J x) volume a b at hi
  change (∫ x in a..b, g x-J x) = 0 at hj
  have e : (fun x => g x-J x+deriv f x) = fun x =>
      g x-U x*w x*P x*D x+wt x*(P x)^2/2 -
        (-w x*(Q x)^2+(w x+2*W 2 x)*(D x)^2-V x*(P x)^2/2) := by
    funext x
    rw [hf]
    dsimp only [J,V]
    ring
  change IntervalIntegrable _ volume a b ∧ (_ : ℝ) = 0
  rw [← e]
  refine ⟨hi.add fAC.intervalIntegrable_deriv,?_⟩
  rw [intervalIntegral.integral_add hi fAC.intervalIntegrable_deriv,hj,fAC.integral_deriv_eq_sub]
  simp [f,ha,hb]


end KS.Stability
