import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Pow

open scoped ContDiff

namespace KS.Stability

/-- The two spatial combinations in the fourth-order reference
potential, with both derivative orders obtained from the same
positive-time profile and spatial normalizer. -/
theorem real_composition_second_fourth (f v : ℝ → ℝ)
    (hf : ContDiff ℝ 4 f) (hv : ContDiff ℝ 4 v) (x : ℝ) :
    let F := fun j y => iteratedDeriv j f (v y)
    let V := fun j => iteratedDeriv j v
    iteratedDeriv 2 (fun y => f (v y)) x = F 1 x*V 2 x+F 2 x*(V 1 x)^2 ∧
    iteratedDeriv 4 (fun y => f (v y)) x = F 1 x*V 4 x+4*F 2 x*V 1 x*V 3 x+
      3*F 2 x*(V 2 x)^2+6*F 3 x*(V 1 x)^2*V 2 x+F 4 x*(V 1 x)^4 := by
  dsimp only
  let F := fun j y => iteratedDeriv j f (v y)
  let V := fun j => iteratedDeriv j v
  have H {g : ℝ → ℝ} (hg : ContDiff ℝ 4 g) (j : ℕ) (hj : j < 4) (y : ℝ) :
      HasDerivAt (iteratedDeriv j g) (iteratedDeriv (j+1) g y) y := by
    rw [iteratedDeriv_succ]
    exact (hg.differentiable_iteratedDeriv j (by exact_mod_cast hj) y).hasDerivAt
  have Hv (j : ℕ) (hj : j < 4) (y : ℝ) : HasDerivAt (V j) (V (j+1) y) y := H hv j hj y
  have Hf (j : ℕ) (hj : j < 4) (y : ℝ) :
      HasDerivAt (F j) (F (j+1) y*V 1 y) y := by
    have H₀ : HasDerivAt v (V 1 y) y := by
      simpa only [V,iteratedDeriv_zero] using Hv 0 (by decide) y
    change HasDerivAt (iteratedDeriv j f ∘ v) _ y
    exact (H hf j hj (v y)).comp y H₀
  have h₁ : iteratedDeriv 1 (fun y => f (v y)) = fun y => F 1 y*V 1 y := by
    rw [iteratedDeriv_one]
    exact funext fun y => by simpa only [F,iteratedDeriv_zero] using (Hf 0 (by decide) y).deriv
  have h₂ : iteratedDeriv 2 (fun y => f (v y)) = fun y => F 1 y*V 2 y+F 2 y*(V 1 y)^2 := by
    change iteratedDeriv (1+1) _ = _
    rw [iteratedDeriv_succ,h₁]
    funext y
    apply ((Hf 1 (by decide) y).fun_mul (Hv 1 (by decide) y)).deriv.trans
    dsimp only [Pi.pow_apply,F,V]
    ring
  have h₃ : iteratedDeriv 3 (fun y => f (v y)) =
      fun y => F 1 y*V 3 y+3*F 2 y*V 1 y*V 2 y+F 3 y*(V 1 y)^3 := by
    change iteratedDeriv (2+1) _ = _
    rw [iteratedDeriv_succ,h₂]
    funext y
    have h := ((Hf 1 (by decide) y).fun_mul (Hv 2 (by decide) y)).fun_add
      ((Hf 2 (by decide) y).fun_mul ((Hv 1 (by decide) y).pow 2))
    apply h.deriv.trans
    dsimp only [Pi.pow_apply,F,V]
    ring
  refine ⟨congrFun h₂ x,?_⟩
  change iteratedDeriv (3+1) _ x = _
  rw [iteratedDeriv_succ,h₃]
  have h₂qp := (((Hf 2 (by decide) x).const_mul 3).fun_mul (Hv 1 (by decide) x)).fun_mul
    (Hv 2 (by decide) x)
  have h := (((Hf 1 (by decide) x).fun_mul (Hv 3 (by decide) x)).fun_add h₂qp).fun_add
    ((Hf 3 (by decide) x).fun_mul ((Hv 1 (by decide) x).pow 3))
  apply h.deriv.trans
  dsimp only [Pi.pow_apply,F,V]
  ring


end KS.Stability
