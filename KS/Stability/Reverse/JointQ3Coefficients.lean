import KS.Stability.Reverse.PhysicalCoercivity
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Bad and wholly weak cell estimates separate the two fourth powers;
no smallness condition on the product of the small-age cap and Θ is used. -/
theorem reverse_joint_q3_coefficients (a A Y : ℝ → ℝ) {k K : ℝ≥0}
    (la : LipschitzWith k a) (lA : LipschitzWith K A)
    (N : MemLp Y 2 volume) (a₄ da₂ : ℝ)
    (cap : ∀ᵐ x ∂volume,Y x≠0 → a x^4≤a₄ ∧ deriv a x^2≤da₂)
    (I₄ : Integrable (fun x => (A x^2*Y x)^2)) (I₂ : Integrable (fun x => (deriv A x*Y x)^2)) :
    let C := fun x => a x+A x
    (∫ x,(C x^2*Y x)^2)≤8*a₄*(∫ x,(Y x)^2)+8*(∫ x,(A x^2*Y x)^2) ∧
    (∫ x,(deriv C x*Y x)^2)≤2*da₂*(∫ x,(Y x)^2)+2*(∫ x,(deriv A x*Y x)^2) := by
  intro C
  have fourth (v w : ℝ) : (v+w)^4≤8*(v^4+w^4) := by
    have H := mul_nonneg (sq_nonneg (v-w)) (show 0≤5*(v+w)^2+2*(v^2+w^2) by positivity)
    linarith only [H]
  constructor
  · have H : (∫ x,(C x^2*Y x)^2)≤∫ x,(8*a₄)*(Y x)^2+8*(A x^2*Y x)^2 := by
      apply integral_mono_of_nonneg (.of_forall (fun _ => sq_nonneg _)) ((N.integrable_sq.const_mul _).add (I₄.const_mul 8))
      filter_upwards [cap] with x hx
      by_cases z : Y x=0
      · simp [z]
      · have f := mul_le_mul_of_nonneg_right (fourth (a x) (A x)) (sq_nonneg (Y x))
        have b := mul_le_mul_of_nonneg_right (hx z).1 (sq_nonneg (Y x))
        dsimp only [C]
        change ((a x+A x)^2*Y x)^2≤8*a₄*(Y x)^2+8*(A x^2*Y x)^2
        linarith only [f,b]
    rw [integral_add (N.integrable_sq.const_mul _) (I₄.const_mul 8),integral_const_mul,integral_const_mul] at H
    exact H
  · have H : (∫ x,(deriv C x*Y x)^2)≤∫ x,(2*da₂)*(Y x)^2+2*(deriv A x*Y x)^2 := by
      apply integral_mono_of_nonneg (.of_forall (fun _ => sq_nonneg _)) ((N.integrable_sq.const_mul _).add (I₂.const_mul 2))
      filter_upwards [cap,la.ae_differentiableAt_real,lA.ae_differentiableAt_real] with x hx ha hA
      by_cases z : Y x=0
      · simp [z]
      · have e : deriv C x=deriv a x+deriv A x := (ha.hasDerivAt.add hA.hasDerivAt).deriv
        rw [e]
        have b := mul_le_mul_of_nonneg_right (hx z).2 (sq_nonneg (Y x))
        change ((deriv a x+deriv A x)*Y x)^2≤2*da₂*(Y x)^2+2*(deriv A x*Y x)^2
        nlinarith only [b,sq_nonneg (deriv a x*Y x-deriv A x*Y x)]
    rw [integral_add (N.integrable_sq.const_mul _) (I₂.const_mul 2),integral_const_mul,integral_const_mul] at H
    exact H
end KS.Stability
