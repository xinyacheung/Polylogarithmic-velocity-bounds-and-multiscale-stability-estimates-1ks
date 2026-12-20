import KS.Stability.PhysicalSpace.LinearizedHeightCutoffLimit

open Set Filter MeasureTheory

namespace KS.Stability

/-- The three cutoff slots in the exact space-time pairing are the
actual derivatives of the cutoff regularized primitive. -/
theorem linearizedHeightCutoffJet_eq_spatial_jet (R : ℝ) (V : ℝ → ℝ)
    (hV : ContDiff ℝ 2 V) (x : ℝ) :
    let χ := physicalLinearizedHeightCutoff R
    let W := fun x => χ x * V x
    linearizedHeightCutoffJet R x (fun j => iteratedDeriv (j : ℕ) V x) =
      fun j : Fin 3 => iteratedDeriv (j : ℕ) W x := by
  dsimp only
  let χ := physicalLinearizedHeightCutoff R
  let W := fun x => χ x * V x
  have hχ : ContDiff ℝ 2 χ := (physicalLinearizedHeightCutoff_smooth R).of_le (by decide)
  have hc : ContDiff ℝ 1 χ := hχ.of_le (by decide)
  have hv : ContDiff ℝ 1 V := hV.of_le (by decide)
  have hχ₁ := hc.differentiable (by decide)
  have hV₁ := hv.differentiable (by decide)
  have hχ₂ : ContDiff ℝ 1 (deriv χ) := hχ.deriv'
  have hV₂ : ContDiff ℝ 1 (deriv V) := hV.deriv'
  have h₁ : deriv W = fun x => deriv χ x * V x + χ x * deriv V x := by
    funext y
    exact ((hχ₁ y).hasDerivAt.fun_mul (hV₁ y).hasDerivAt).deriv
  have h₁' : deriv W x = _ := congrFun h₁ x
  have h₂ : deriv (deriv W) x =
      deriv (deriv χ) x * V x + deriv χ x * deriv V x +
      (deriv χ x * deriv V x + χ x * deriv (deriv V) x) := by
    rw [h₁]
    exact (((hχ₂.differentiable (by decide) x).hasDerivAt.fun_mul (hV₁ x).hasDerivAt).fun_add
      ((hχ₁ x).hasDerivAt.fun_mul (hV₂.differentiable (by decide) x).hasDerivAt)).deriv
  funext j
  fin_cases j
  · rfl
  · change χ x * iteratedDeriv 1 V x + deriv χ x * iteratedDeriv 0 V x = iteratedDeriv 1 W x
    rw [iteratedDeriv_one, iteratedDeriv_zero, iteratedDeriv_one, h₁']
    ring
  · change χ x * iteratedDeriv 2 V x + 2 * deriv χ x * iteratedDeriv 1 V x +
      iteratedDeriv 2 χ x * iteratedDeriv 0 V x = iteratedDeriv 2 W x
    have hD₂ (f : ℝ → ℝ) : iteratedDeriv 2 f = deriv (deriv f) := by
      rw [show (2 : ℕ) = 1+1 by decide, iteratedDeriv_succ, iteratedDeriv_one]
    simp only [hD₂, iteratedDeriv_one, iteratedDeriv_zero, h₂]
    ring

/-- The weak density of the spatial cutoff vanishes outside the
rectangle's two side faces, including all derivative slots. -/
theorem linearizedHeightCutoffJet_eq_zero_outside {R : ℝ} (hR : 0 < R)
    (x : ℝ) (hx : x ∉ Ioc (-(3*R)) (3*R)) (v : Fin 3 → ℝ) :
    linearizedHeightCutoffJet R x v = 0 := by
  have hout : 2*R < |x| := by
    by_contra! h
    exact hx ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩
  have h := (physicalLinearizedHeightCutoff_geometry hR x).2.2.2 hout
  have h₀ : physicalLinearizedHeightCutoff R x = 0 := h 0
  have h₁ : deriv (physicalLinearizedHeightCutoff R) x = 0 :=
    by simpa only [iteratedDeriv_one] using h 1
  have h₂ := h 2
  funext j
  fin_cases j <;> simp [linearizedHeightCutoffJet,h₀,h₁,h₂]


end KS.Stability
