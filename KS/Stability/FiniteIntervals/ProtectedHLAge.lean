import KS.Stability.FiniteIntervals.ProtectedHLMinimum

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology

namespace KS.Stability

/-- Shrinking the age contracts the actual minimizing foot towards the
receiver inside the SAME finite interval. No exterior height is used. -/
theorem finiteProtectedHLValue_age_difference {H : ℝ → ℝ}
    {a b σ τ x M : ℝ} (hσ : 0<σ) (hστ : σ≤τ) (hM : 0≤M)
    (hx : x∈Icc a b)
    (hH : ∀ y∈Icc a b,∀ z∈Icc a b,|H y-H z|≤M*|y-z|) :
    0≤finiteProtectedHLValue H a b σ x-finiteProtectedHLValue H a b τ x ∧
    finiteProtectedHLValue H a b σ x-finiteProtectedHLValue H a b τ x
      ≤(τ-σ)*M^2/2 := by
  have hτ : 0<τ := hσ.trans_le hστ
  obtain ⟨y,hy,hmτ,heτ,_⟩ := finiteProtectedHLValue_attained hτ hM hx hH
  obtain ⟨w,hw,hmσ,heσ,_⟩ := finiteProtectedHLValue_attained hσ hM hx hH
  have hmono : finiteProtectedHLValue H a b τ x≤finiteProtectedHLValue H a b σ x := calc
    _ ≤ shallowForesightAction H τ x w := heτ.trans_le (hmτ w hw)
    _ ≤ shallowForesightAction H σ x w := by
      simpa only [shallowForesightAction,add_comm] using add_le_add_left (div_le_div_of_nonneg_left (sq_nonneg (x-w))
        (by positivity : 0<2*σ) (show 2*σ≤2*τ by linarith only [hστ])) (H w)
    _ = _ := heσ.symm
  refine ⟨sub_nonneg.mpr hmono,?_⟩
  let θ := σ/τ
  let z := (1-θ)*x+θ*y
  have hθ₀ : 0≤θ := div_nonneg hσ.le hτ.le
  have hθ₁ : θ≤1 := (div_le_one hτ).mpr hστ
  have hz : z∈Icc a b :=
    (convex_Icc a b) hx hy (sub_nonneg.mpr hθ₁) hθ₀ (by ring)
  have hdz : x-z=θ*(x-y) := by dsimp [z]; ring
  have hdist : |z-y|=(1-θ)*|x-y| := by
    rw [show z-y=(1-θ)*(x-y) by dsimp [z]; ring,abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hθ₁)]
  have hheight : H z-H y≤M*|z-y| := (le_abs_self _).trans (hH z hz y hy)
  have hQ : finiteProtectedHLValue H a b σ x≤shallowForesightAction H σ x z :=
    heσ.trans_le (hmσ z hz)
  calc
    _ ≤ shallowForesightAction H σ x z-shallowForesightAction H τ x y :=
      sub_le_sub hQ heτ.ge
    _ ≤ M*|z-y|+(x-z)^2/(2*σ)-(x-y)^2/(2*τ) := by
      dsimp only [shallowForesightAction]
      linarith only [hheight]
    _ = (τ-σ)*(M*(|x-y|/τ)-(|x-y|/τ)^2/2) := by
      rw [hdist,hdz,mul_pow,← sq_abs (x-y)]
      dsimp only [θ]
      field_simp [hσ.ne',hτ.ne']
      ring
    _ ≤ (τ-σ)*M^2/2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hστ) (sq_nonneg (M-|x-y|/τ))]


end KS.Stability
