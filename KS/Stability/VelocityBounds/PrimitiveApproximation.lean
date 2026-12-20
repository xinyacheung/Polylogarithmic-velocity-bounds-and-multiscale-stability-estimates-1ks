import KS.Foundations.H1RealLinear

/-! # Approximation of real L² slopes by derivatives of real H¹ functions -/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace KS.Stability.VelocityBounds

private def symbol (x : ℝ) : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)

private def freqCut (n : ℕ) (x : ℝ) : ℂ :=
  if 1 / ((n : ℝ) + 1) ≤ |x| then 1 else 0

private noncomputable def invCut (n : ℕ) (x : ℝ) : ℂ := freqCut n x / symbol x

private theorem freqCut_top (n : ℕ) : MemLp (freqCut n) ∞ volume := by
  have hm : Measurable (freqCut n) := by
    unfold freqCut
    exact Measurable.ite (measurableSet_le (measurable_const (a := (1 / ((n : ℝ) + 1)))) continuous_abs.measurable)
      measurable_const measurable_const
  exact memLp_top_of_bound hm.aestronglyMeasurable 1
    (.of_forall fun x => by unfold freqCut; split <;> simp)

private theorem invCut_top (n : ℕ) : MemLp (invCut n) ∞ volume := by
  have hm : Measurable symbol := by unfold symbol; fun_prop
  refine memLp_top_of_bound ((freqCut_top n).aemeasurable.div hm.aemeasurable).aestronglyMeasurable
    ((n : ℝ) + 1) ?_
  · refine .of_forall fun x => ?_
    have hn : 0 < (n : ℝ) + 1 := by positivity
    unfold invCut freqCut
    split
    · rename_i h
      rw [norm_div, norm_one, show ‖symbol x‖ = 2 * Real.pi * |x| by
        simp [symbol, abs_of_pos Real.pi_pos]]
      have hp : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      have hx : 0 < |x| := (one_div_pos.mpr hn).trans_le h
      calc
        1 / (2 * Real.pi * |x|) ≤ 1 / |x| :=
          one_div_le_one_div_of_le hx (le_mul_of_one_le_left hx.le hp)
        _ ≤ 1 / (1 / ((n : ℝ) + 1)) := one_div_le_one_div_of_le (one_div_pos.mpr hn) h
        _ = _ := by simp [one_div]
    · rw [zero_div, norm_zero]
      exact hn.le

private theorem symbol_mul_invCut (n : ℕ) (x : ℝ) :
    symbol x * invCut n x = freqCut n x := by
  by_cases hx : x = 0
  · subst x
    simp [symbol, invCut, freqCut, show (0 : ℝ) < (n : ℝ) + 1 by positivity]
  · unfold invCut
    have hs : symbol x ≠ 0 := by
      unfold symbol
      exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hx)
    field_simp

private theorem star_cut (q : ℝ → ℂ) (hq : MemLp q ∞ volume)
    (symm : ∀ x, star (q (-x)) = q x) (f : L2) (hf : star f = f) :
    star (boundedFourierMultiplier q hq f) = boundedFourierMultiplier q hq f := by
  apply fourierL2.injective
  rw [fourierL2_star]
  apply Lp.ext
  have hr := coeFn_fourierL2_boundedFourierMultiplier q hq f
  have reflected := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp hr
  have H : fourierL2 f =ᵐ[volume] fun x => star (fourierL2 f (-x)) := by
    simpa only [← fourierL2_star, hf] using coeFn_conjugateReflectionL2 (fourierL2 f)
  filter_upwards [coeFn_conjugateReflectionL2 (fourierL2 (boundedFourierMultiplier q hq f)),
    hr, reflected, H] with x a b c d
  simp only [Function.comp_apply] at c
  rw [a, c, b, star_mul, symm, ← d, mul_comm]

private theorem invCut_real (n : ℕ) (x : ℝ) :
    star (invCut n (-x)) = invCut n x := by
  have sym : star (symbol (-x)) = symbol x := by
    simp only [symbol, Complex.star_def, map_mul, map_neg, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]
  change star (freqCut n (-x) / symbol (-x)) = freqCut n x / symbol x
  rw [star_div₀]
  change star (freqCut n (-x)) / star (symbol (-x)) = _
  rw [sym]
  unfold freqCut
  rw [abs_neg]
  split <;> simp

theorem real_bounded_primitive_approximation (f : L2) (hf : star f = f) (n : ℕ) :
    ∃ H : H1, star (h1ToL2 H) = h1ToL2 H ∧
      h1D1 H = boundedFourierMultiplier (freqCut n) (freqCut_top n) f ∧ ‖h1D1 H‖ ≤ ‖f‖ := by
  let a := boundedFourierMultiplier (invCut n) (invCut_top n) f
  let b := boundedFourierMultiplier (freqCut n) (freqCut_top n) f
  have hb : fourierL2 b =ᵐ[volume] fun x => symbol x * fourierL2 a x := by
    filter_upwards [coeFn_fourierL2_boundedFourierMultiplier (invCut n) (invCut_top n) f,
      coeFn_fourierL2_boundedFourierMultiplier (freqCut n) (freqCut_top n) f] with x h₁ h₂
    rw [h₁, h₂, ← mul_assoc, symbol_mul_invCut]
  have hd := distribution_derivative_fourierL2_symm (fourierL2 a) (fourierL2 b) hb
  simp only [LinearIsometryEquiv.symm_apply_apply] at hd
  refine ⟨h1GraphLift (a, b), ?_, h1D1_h1GraphLift a b hd, ?_⟩
  · rw [h1ToL2_h1GraphLift a b hd]
    exact star_cut _ _ (invCut_real n) f hf
  · rw [h1D1_h1GraphLift a b hd]
    simpa only [one_mul] using norm_boundedFourierMultiplier_apply_le (freqCut n) (freqCut_top n) 1
      (fun x => by unfold freqCut; split <;> simp) f

theorem tendsto_real_frequency_cut (f : L2) :
    Tendsto (fun n : ℕ => boundedFourierMultiplier (freqCut n) (freqCut_top n) f) atTop (𝓝 f) := by
  let g := fourierL2 f
  let G := fun n : ℕ => boundedL2Multiplier (freqCut n) (freqCut_top n) g
  let F := fun n x => ‖freqCut n x * g x - g x‖ ^ 2
  have cutoff : ∀ᵐ x : ℝ ∂volume, ∀ᶠ n : ℕ in atTop, freqCut n x = 1 := by
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with x hx
    have h := tendsto_natCast_atTop_atTop.eventually_ge_atTop (|x|⁻¹ : ℝ)
    filter_upwards [h] with n hn
    have xp := abs_pos.mpr hx
    have d : 1 / ((n : ℝ) + 1) ≤ |x| := by
      apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
      have e := mul_le_mul_of_nonneg_left hn xp.le
      rw [mul_inv_cancel₀ xp.ne'] at e
      nlinarith only [e,xp]
    exact ite_eq_left d
  have ie : Integrable (fun x => ‖g x‖ ^ 2) volume :=
    ((Lp.memLp g).norm.integrable_sq)
  have dom (n : ℕ) : ∀ᵐ x ∂volume, ‖F n x‖ ≤ ‖g x‖ ^ 2 := by
    refine .of_forall fun x => ?_
    dsimp only [F,freqCut]
    split <;> simp
  have intlim : Tendsto (fun n => ∫ x, F n x) atTop (𝓝 (0 : ℝ)) := by
    have H := tendsto_integral_of_dominated_convergence (fun x => ‖g x‖ ^ 2)
      (fun n => (((freqCut_top n).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)).sub
        (Lp.aestronglyMeasurable g)).norm.pow 2) ie dom
      (f := fun _ => (0 : ℝ)) (by
        filter_upwards [cutoff] with x hx
        apply tendsto_const_nhds.congr'
        filter_upwards [hx] with n hn
        simp [hn])
    dsimp only [F]
    simpa only [integral_zero,Pi.pow_apply,Pi.sub_apply,Pi.mul_apply] using H
  have norm2 (n : ℕ) : ‖G n - g‖ ^ 2 = ∫ x, F n x := by
    rw [l2_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (G n) g,coeFn_boundedL2Multiplier (freqCut n) (freqCut_top n) g] with x h hx
    simpa only [F,h,Pi.sub_apply] using congrArg (fun y : ℂ => ‖y - g x‖ ^ 2) hx
  have hnorm : Tendsto (fun n => ‖G n - g‖) atTop (𝓝 0) := by
    have H := Real.continuous_sqrt.continuousAt.tendsto.comp intlim
    simpa only [Function.comp_def, ← norm2, Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using H
  have H : Tendsto G atTop (𝓝 g) := by
    rwa [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [G,g,Function.comp_def,boundedFourierMultiplier_apply, LinearIsometryEquiv.symm_apply_apply] using
    fourierL2.symm.continuous.continuousAt.tendsto.comp H

theorem exists_real_primitive_slope_sequence (f : L2) (hf : star f = f) :
    ∃ H : ℕ → H1, (∀ n, star (h1ToL2 (H n)) = h1ToL2 (H n)) ∧
      (∀ n, ‖h1D1 (H n)‖ ≤ ‖f‖) ∧ Tendsto (fun n => h1D1 (H n)) atTop (𝓝 f) := by
  choose H real eq bound using real_bounded_primitive_approximation f hf
  exact ⟨H, real, bound, by simpa only [eq] using tendsto_real_frequency_cut f⟩

end KS.Stability.VelocityBounds
