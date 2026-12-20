import KS.Stability.Flanks.FlankCompositionJets

open scoped ContDiff

namespace KS.Stability

/-- The first and third rows of the same scalar composition formula. -/
theorem real_composition_first_third (f v : ℝ → ℝ)
    (hf : ContDiff ℝ 4 f) (hv : ContDiff ℝ 4 v) (x : ℝ) :
    let F := fun j y => iteratedDeriv j f (v y)
    let V := fun j => iteratedDeriv j v
    iteratedDeriv 1 (fun y => f (v y)) x = F 1 x*V 1 x ∧
    iteratedDeriv 3 (fun y => f (v y)) x = F 1 x*V 3 x+
      3*F 2 x*V 1 x*V 2 x+F 3 x*(V 1 x)^3 := by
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
  refine ⟨?_,?_⟩
  · rw [iteratedDeriv_one]
    simpa only [F,iteratedDeriv_zero] using (Hf 0 (by decide) x).deriv
  · have e₂ : iteratedDeriv 2 (fun y => f (v y)) = fun y => F 1 y*V 2 y+F 2 y*(V 1 y)^2 :=
      funext fun y => (real_composition_second_fourth f v hf hv y).1
    change iteratedDeriv (2+1) _ x = _
    rw [iteratedDeriv_succ,e₂]
    have h := ((Hf 1 (by decide) x).fun_mul (Hv 2 (by decide) x)).fun_add
      ((Hf 2 (by decide) x).fun_mul ((Hv 1 (by decide) x).pow 2))
    apply h.deriv.trans
    dsimp only [Pi.pow_apply,F,V]
    ring


end KS.Stability
