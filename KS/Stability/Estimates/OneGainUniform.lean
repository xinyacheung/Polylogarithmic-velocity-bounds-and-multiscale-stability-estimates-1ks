import KS.Stability.Estimates.SchurScalarGrowth

namespace KS.Stability

/-- Fixed physical weights determine a single coefficient independent of the
window cost. This is the form consumed by the additive-clock product. -/
theorem one_gain_uniform (w v D L q Z : ℝ) (hw : 0 < w)
    (hv : 0 ≤ v) (hD : 0 ≤ D) (hL : 0 ≤ L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ gB gb e₀ e₁ : ℝ, 0 ≤ gB → 0 ≤ gb → 0 ≤ e₀ →
    let g := gB+gb
    let N := Real.sqrt (((v+D*g)/w)*Real.exp (L*g))
    let C := (max N (Real.sqrt 2)/q)*Z
    e₁-e₀ ≤ (v*gB+gb)*(C*C/w)*e₀ →
    e₁-e₀ ≤ K*g*Real.exp (K*g)*e₀ := by
  let A := ((v+D)/w+2)*(Z/q)^2
  let K := max ((v+1)*A/w) (1+L)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hK : 1+L ≤ K := le_max_right _ _
  refine ⟨K,(by linarith),?_⟩
  intro gB gb e₀ e₁ hB hb he g N C hstep
  have hg : 0 ≤ g := add_nonneg hB hb
  have hcost : v*gB+gb ≤ (v+1)*g := by dsimp [g]; nlinarith only [hB,mul_nonneg hv hb]
  have hC : C*C ≤ A*Real.exp ((1+L)*g) := schur_scalar_growth w v D L g q Z hw hv hD hL hg
  have hcost' := mul_le_mul hcost (div_le_div_of_nonneg_right hC hw.le)
    (div_nonneg (mul_self_nonneg C) hw.le) (mul_nonneg (by positivity) hg)
  apply hstep.trans
  apply mul_le_mul_of_nonneg_right _ he
  apply hcost'.trans
  calc
    _ = ((v+1)*A/w)*g*Real.exp ((1+L)*g) := by ring
    _ ≤ K*g*Real.exp (K*g) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hg)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hK hg)) (Real.exp_nonneg _) _
      exact mul_nonneg (by linarith) hg

end KS.Stability