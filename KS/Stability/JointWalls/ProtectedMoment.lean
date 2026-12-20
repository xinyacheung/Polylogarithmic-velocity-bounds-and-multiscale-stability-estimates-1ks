import KS.Stability.Reverse.PhysicalWeightedPair
open Set MeasureTheory
namespace KS.Stability
/-- Uniform physical wall moment. The test can be the genuine zero extension,
so no pointwise estimate at either wall is needed. -/
theorem joint_wall_protected_moment {Y F : ℝ → ℝ} {a b C : ℝ}
    (hY : MemLp Y 2 volume) (hF : Measurable F)
    (out : ∀ x,x∉Ioo a b → Y x=0) (cap : ∀ x∈Ioo a b,|F x|≤C) :
    Integrable (fun x => F x*(Y x)^2) ∧ (∫ x,F x*(Y x)^2)≤C*(∫ x,(Y x)^2) := by
  have B : ∀ x,‖F x*(Y x)^2‖≤C*(Y x)^2 := by
    intro x
    by_cases h : x∈Ioo a b
    · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (Y x))]
      exact mul_le_mul_of_nonneg_right (cap x h) (sq_nonneg _)
    · simp [out x h]
  have iC := hY.integrable_sq.const_mul C
  have iF := iC.mono' (hF.aestronglyMeasurable.mul (hY.aestronglyMeasurable.pow 2)) (.of_forall B)
  refine ⟨iF,?_⟩
  rw [←integral_const_mul]
  exact integral_mono iF iC (fun x => (le_abs_self _).trans (B x))
end KS.Stability