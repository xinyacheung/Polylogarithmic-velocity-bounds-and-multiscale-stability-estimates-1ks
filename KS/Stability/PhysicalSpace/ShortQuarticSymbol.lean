import KS.Stability.PhysicalSpace.ShortQuarticKernelL1

open MeasureTheory
open scoped FourierTransform ENNReal NNReal

namespace KS.Stability

/-- The actual order-j multiplier meets the symbol-side hypotheses of
the L¹ kernel representation and the original L² operator. -/
theorem physical_short_quartic_symbol_properties (j : ℕ) (hj : j ≤ 2)
    (τ : ℝ≥0) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) :
    let g := fun ξ => ((((2*Real.pi*ξ : ℝ) : ℂ)*Complex.I)^j * frequencyMultiplier 0 τ ξ)
    Continuous g ∧ Integrable g ∧ MemLp g ∞ volume := by
  dsimp only
  let r := (τ : ℝ)^(1/4 : ℝ)
  let a := 2*Real.pi*r
  let b := r^2
  let f := naturalQuarticAngularMultiplier j b
  let g := fun ξ => ((((2*Real.pi*ξ : ℝ) : ℂ)*Complex.I)^j * frequencyMultiplier 0 τ ξ)
  have hr : 0 < r := Real.rpow_pos_of_pos hτ _
  have hr₁ : r ≤ 1 := Real.rpow_le_one τ.property hτ₁ (by norm_num)
  have ha : 0 < a := by dsimp only [a]; positivity
  have hb₀ : 0 ≤ b := sq_nonneg _
  have hb₁ : b ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hr.le hr₁ 2
  have eg : g = fun x => ((r⁻¹ : ℝ) : ℂ)^j*f (a*x) :=
    funext (physical_quartic_multiplier_normalized j τ hτ)
  have hfc : Continuous f := (naturalQuartic_frequency_jet_majorant j hj b hb₀ hb₁).1.continuous
  have hgc : Continuous g := by
    rw [eg]
    exact continuous_const.mul (hfc.comp (continuous_const.mul continuous_id))
  have hdom (x : ℝ) : ‖f x‖ ≤ (1+x^2)*Real.exp 1*Real.exp (-(x^2)) := by
    have ep : |x|^j ≤ 1+x^2 := by
      interval_cases j
      · simp only [pow_zero]
        nlinarith only [sq_nonneg x]
      · simp only [pow_one]
        nlinarith only [sq_abs x,sq_nonneg (|x|-1)]
      · rw [sq_abs]
        linarith
    have ex : Real.exp (-(x^4)+b*x^2) ≤ Real.exp 1*Real.exp (-(x^2)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [sq_nonneg (x^2-1),mul_nonneg (sub_nonneg.mpr hb₁) (sq_nonneg x)]
    dsimp only [f,naturalQuarticAngularMultiplier]
    simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,
      mul_one,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul ep ex (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  have e₀ : Integrable (fun x : ℝ => Real.exp (-(x^2))) := by
    simpa only [neg_mul,one_mul] using integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
  have e₂ : Integrable (fun x : ℝ => x^2*Real.exp (-(x^2))) := by
    have H := integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
      (show (-1 : ℝ) < (↑(2 : ℕ) : ℝ) by norm_num)
    simpa only [neg_mul,one_mul,Real.rpow_natCast] using H
  have e : Integrable (fun x : ℝ => (1+x^2)*Real.exp 1*Real.exp (-(x^2))) := by
    convert (e₀.add e₂).const_mul (Real.exp 1) using 1
    funext x
    change (1+x^2)*Real.exp 1*Real.exp (-(x^2)) =
       Real.exp 1*(Real.exp (-(x^2)) + x^2*Real.exp (-(x^2)))
    ring
  have hfi : Integrable f := e.mono' hfc.aestronglyMeasurable (Filter.Eventually.of_forall hdom)
  have hfb (x : ℝ) : ‖f x‖ ≤ Real.exp 1 := by
    have H := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x^2)) (Real.exp_pos (-(x^2))).le
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at H
    exact (hdom x).trans (by
      nlinarith only [mul_le_mul_of_nonneg_left H (Real.exp_pos 1).le])
  refine ⟨hgc,?_ ,?_⟩
  · change Integrable g
    rw [eg]
    exact (hfi.comp_mul_left' ha.ne').const_mul (((r⁻¹ : ℝ) : ℂ)^j)
  · change MemLp g ∞ volume
    apply memLp_top_of_bound hgc.aestronglyMeasurable ((r⁻¹)^j*Real.exp 1)
    apply Filter.Eventually.of_forall
    intro x
    rw [eg]
    simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    exact mul_le_mul_of_nonneg_left (hfb _) (pow_nonneg (inv_nonneg.mpr hr.le) j)


end KS.Stability
