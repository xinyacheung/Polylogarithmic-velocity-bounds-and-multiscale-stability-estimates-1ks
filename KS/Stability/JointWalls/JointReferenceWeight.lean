import KS.Stability.Estimates.HeightConjugationForm
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Sqrt

open Set Filter MeasureTheory
open scoped NNReal ContDiff

namespace KS.Stability

/-- Adding a positive local reference weight to the ancestor height
weight uses a logarithmic slope. This keeps the single pressure slot. -/
theorem joint_reference_weight_coefficients
    (B w U : ℝ → ℝ → ℝ) (t x : ℝ) (hw : ∀ y, 0 < w t y)
    (hb : Differentiable ℝ (B t)) (hb₂ : DifferentiableAt ℝ (deriv (B t)) x)
    (hbₜ : DifferentiableAt ℝ (fun τ => B τ x) t)
    (hwₓ : ContDiff ℝ 2 (w t)) (hwₜ : DifferentiableAt ℝ (fun τ => w τ x) t) :
    let b₀ := fun τ y => -(Real.log (w τ y))/2
    let C := fun τ y => B τ y+b₀ τ y
    let A := deriv (B t)
    let A₀ := deriv (b₀ t)
    let m := deriv (U t) x/2-(deriv (fun τ => B τ x) t+U t x*A x)
    Real.exp (-C t x) = Real.sqrt (w t x)*Real.exp (-B t x) ∧
    deriv (C t) x = A x+A₀ x ∧
    deriv (deriv (C t)) x = deriv A x+deriv A₀ x ∧
    deriv (U t) x/2-(deriv (fun τ => C τ x) t+U t x*deriv (C t) x) =
      m+(deriv (fun τ => Real.log (w τ x)) t+U t x*deriv (fun y => Real.log (w t y)) x)/2 := by
  dsimp only
  let b₀ := fun τ y => -(Real.log (w τ y))/2
  let C := fun τ y => B τ y+b₀ τ y
  let A := deriv (B t)
  let A₀ := deriv (b₀ t)
  have hc₀ : ContDiff ℝ 2 (b₀ t) := ((hwₓ.log (fun y => (hw y).ne')).neg).div_const 2
  have hd₀ := hc₀.differentiable (by norm_num)
  have h₀x (y : ℝ) : HasDerivAt (C t) (A y+A₀ y) y :=
    (hb y).hasDerivAt.fun_add (hd₀ y).hasDerivAt
  have h₀ : deriv (C t) = fun y => A y+A₀ y := funext fun y => (h₀x y).deriv
  have h₀₂ : DifferentiableAt ℝ A₀ x := hc₀.differentiable_deriv_two x
  have hlogx : deriv (b₀ t) x = -(deriv (fun y => Real.log (w t y)) x)/2 := by
    have H := ((hwₓ.differentiable (by norm_num) x).log (hw x).ne').hasDerivAt
    exact (H.neg.div_const 2).deriv
  have hlogt : deriv (fun τ => b₀ τ x) t = -(deriv (fun τ => Real.log (w τ x)) t)/2 := by
    exact (((hwₜ.log (hw x).ne').hasDerivAt).neg.div_const 2).deriv
  have h₀t : deriv (fun τ => C τ x) t = deriv (fun τ => B τ x) t+deriv (fun τ => b₀ τ x) t := by
    exact (hbₜ.hasDerivAt.fun_add ((hwₜ.log (hw x).ne').hasDerivAt.neg.div_const 2).differentiableAt.hasDerivAt).deriv
  refine ⟨?_,(h₀x x).deriv,?_,?_⟩
  · have H : (Real.exp (Real.log (w t x)/2))^2 = w t x := by
      rw [← Real.exp_nat_mul]
      change Real.exp ((2 : ℝ)*(Real.log (w t x)/2)) = w t x
      rw [show (2 : ℝ)*(Real.log (w t x)/2) = Real.log (w t x) by ring,Real.exp_log (hw x)]
    have hS : Real.sqrt (w t x) = Real.exp (Real.log (w t x)/2) :=
      (congrArg Real.sqrt H.symm).trans (Real.sqrt_sq (Real.exp_nonneg _))
    change Real.exp (-(B t x+-(Real.log (w t x))/2)) = _
    rw [hS,← Real.exp_add]
    congr 1
    ring
  · change deriv (deriv (C t)) x = _
    rw [h₀]
    exact (hb₂.hasDerivAt.fun_add h₀₂.hasDerivAt).deriv
  · change deriv (U t) x/2-(deriv (fun τ => C τ x) t+U t x*deriv (C t) x) = _
    rw [h₀t,(h₀x x).deriv,show A₀ x = -(deriv (fun y => Real.log (w t y)) x)/2 from hlogx,hlogt]
    dsimp only [A]
    ring


end KS.Stability