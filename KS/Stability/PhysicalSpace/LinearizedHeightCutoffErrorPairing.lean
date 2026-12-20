import KS.Stability.PhysicalSpace.LinearizedHeightCutoffEstimate
import KS.Stability.PhysicalSpace.LinearizedHeightCutoffFamily

open Set Filter MeasureTheory

namespace KS.Stability

/-- Cutoff residual in the actual weight pairing, with its derivative
cost at a fixed smoothing scale. No spatial tail rate is needed. -/
theorem linearizedHeightCutoffSource_weight_pairing_cap :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (R x : ℝ) (b V U : ℝ → ℝ) (L S : ℝ),
      1 ≤ R → 0 ≤ L → |U x| ≤ L → -b x ≤ S →
      let χ := physicalLinearizedHeightCutoff R
      let Q := Real.exp (-2*b x) * χ x * V x
      |Q * linearizedHeightCutoffSource χ V U x| ≤
        (Real.exp (2*S) * B * (18+L) / R) *
          ((V x)^2+(deriv V x)^2+(iteratedDeriv 2 V x)^2+(iteratedDeriv 3 V x)^2) := by
  obtain ⟨B,hB,hcap⟩ := physicalLinearizedHeightCutoff_derivative_cap
  refine ⟨B,hB,fun R x b V U L S hR hL hU hb => ?_⟩
  dsimp only
  let χ := physicalLinearizedHeightCutoff R
  have hp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hC : 0 ≤ B/R := div_nonneg hB hp.le
  have h₁ : |deriv χ x| ≤ B/R := by
    simpa only [χ, iteratedDeriv_one] using hcap R x 1 hR le_rfl (by decide)
  have he := linearizedHeightCutoffSource_abs_le χ V U x hC hL h₁
    (hcap R x 2 hR (by decide) (by decide)) (hcap R x 3 hR (by decide) (by decide))
    (hcap R x 4 hR (by decide) (by decide)) hU
  obtain ⟨hχ₀,hχ₁,_,_⟩ := physicalLinearizedHeightCutoff_geometry hp x
  have hE : Real.exp (-2*b x) ≤ Real.exp (2*S) :=
    Real.exp_le_exp.mpr (by linarith)
  let a := |V x|
  let d₁ := |deriv V x|
  let d₂ := |iteratedDeriv 2 V x|
  let d₃ := |iteratedDeriv 3 V x|
  have ha : 0 ≤ a := abs_nonneg _
  let J := (V x)^2+(deriv V x)^2+(iteratedDeriv 2 V x)^2+(iteratedDeriv 3 V x)^2
  have h₀ : a*a ≤ J := by
    dsimp only [a,J]; rw [← sq, sq_abs]
    linarith only [sq_nonneg (deriv V x), sq_nonneg (iteratedDeriv 2 V x), sq_nonneg (iteratedDeriv 3 V x)]
  have h₁' : a*d₁ ≤ J := by
    have hh := sq_nonneg (a-d₁)
    dsimp only [a,d₁,J] at hh ⊢
    rw [sub_sq, sq_abs, sq_abs] at hh
    nlinarith only [hh, sq_nonneg (V x), sq_nonneg (deriv V x), sq_nonneg (iteratedDeriv 2 V x), sq_nonneg (iteratedDeriv 3 V x)]
  have h₂' : a*d₂ ≤ J := by
    have hh := sq_nonneg (a-d₂)
    dsimp only [a,d₂,J] at hh ⊢
    rw [sub_sq, sq_abs, sq_abs] at hh
    nlinarith only [hh, sq_nonneg (V x), sq_nonneg (deriv V x), sq_nonneg (iteratedDeriv 2 V x), sq_nonneg (iteratedDeriv 3 V x)]
  have h₃' : a*d₃ ≤ J := by
    have hh := sq_nonneg (a-d₃)
    dsimp only [a,d₃,J] at hh ⊢
    rw [sub_sq, sq_abs, sq_abs] at hh
    nlinarith only [hh, sq_nonneg (V x), sq_nonneg (deriv V x), sq_nonneg (iteratedDeriv 2 V x), sq_nonneg (iteratedDeriv 3 V x)]
  have hJ : a*(4*d₃+6*d₂+6*d₁+(2+L)*a) ≤ (18+L)*J := by
    nlinarith only [mul_le_mul_of_nonneg_left h₀ (show 0 ≤ 2+L by linarith), h₁',h₂',h₃']
  change |Real.exp (-2*b x) * χ x * V x * linearizedHeightCutoffSource χ V U x| ≤ _
  have hχp : 0 ≤ χ x := hχ₀
  simp only [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hχp]
  calc
    _ ≤ Real.exp (2*S) * a * ((B/R)*(4*d₃+6*d₂+6*d₁+(2+L)*a)) := by
      have hh : Real.exp (-2*b x)*χ x ≤ Real.exp (2*S) := by
        simpa only [mul_one] using mul_le_mul hE hχ₁ hχ₀ (Real.exp_nonneg _)
      exact mul_le_mul (mul_le_mul_of_nonneg_right hh ha) he (abs_nonneg _)
        (mul_nonneg (Real.exp_nonneg _) ha)
    _ = (Real.exp (2*S)*(B/R)) * (a*(4*d₃+6*d₂+6*d₁+(2+L)*a)) := by ring
    _ ≤ (Real.exp (2*S)*(B/R))*((18+L)*J) :=
      mul_le_mul_of_nonneg_left hJ (mul_nonneg (Real.exp_nonneg _) hC)
    _ = _ := by dsimp only [J]; ring


end KS.Stability
