import KS.Stability.PhysicalSpace.LinearizedHeightCutoffSource
import Mathlib.MeasureTheory.Function.L2Space

open Set Filter MeasureTheory

namespace KS.Stability

/-- All four cutoff slots are bounded by the same small derivative cap.
The third derivative lies on the already smoothed trajectory. -/
theorem linearizedHeightCutoffSource_abs_le
    (χ V U : ℝ → ℝ) (x : ℝ) {C L : ℝ}
    (_hC : 0 ≤ C) (hL : 0 ≤ L)
    (h₁ : |deriv χ x| ≤ C) (h₂ : |iteratedDeriv 2 χ x| ≤ C)
    (h₃ : |iteratedDeriv 3 χ x| ≤ C) (h₄ : |iteratedDeriv 4 χ x| ≤ C)
    (hU : |U x| ≤ L) :
    |linearizedHeightCutoffSource χ V U x| ≤ C *
      (4 * |iteratedDeriv 3 V x| + 6 * |iteratedDeriv 2 V x| + 6 * |deriv V x| +
        (2+L) * |V x|) := by
  let a := deriv χ x
  let b := iteratedDeriv 2 χ x
  let c := iteratedDeriv 3 χ x
  let d := iteratedDeriv 4 χ x
  have hc' : |4*c + 2*a| ≤ 6*C := by
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [h₁, h₃]
  have hd' : |d + b + U x * a| ≤ (2+L)*C := by
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) (le_of_eq (abs_mul _ _))).trans ?_
    have hmul := mul_le_mul hU h₁ (abs_nonneg _) hL
    linarith only [h₂, h₄, hmul]
  let X := 4 * a * iteratedDeriv 3 V x
  let Y := 6 * b * iteratedDeriv 2 V x
  let Z := (4*c+2*a)*deriv V x
  let W := (d+b+U x*a)*V x
  change |X+Y+Z+W| ≤ _
  have hx : |X| ≤ C * (4 * |iteratedDeriv 3 V x|) := by
    dsimp only [X]
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    calc
      _ ≤ (4*C) * |iteratedDeriv 3 V x| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by norm_num)) (abs_nonneg _)
      _ = _ := by ring
  have hy : |Y| ≤ C * (6 * |iteratedDeriv 2 V x|) := by
    dsimp only [Y]
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
    calc
      _ ≤ (6*C) * |iteratedDeriv 2 V x| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by norm_num)) (abs_nonneg _)
      _ = _ := by ring
  have hz : |Z| ≤ C * (6 * |deriv V x|) := by
    dsimp only [Z]
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hc' (abs_nonneg _)).trans_eq (by ring)
  have hw : |W| ≤ C * ((2+L) * |V x|) := by
    dsimp only [W]
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hd' (abs_nonneg _)).trans_eq (by ring)
  calc
    _ ≤ |X|+|Y|+|Z|+|W| :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le (X+Y) Z).trans
        (add_le_add (abs_add_le X Y) le_rfl)) le_rfl)
    _ ≤ _ := by linarith only [hx, hy, hz, hw]

/-- Whole-line square-integrability and the quantitative cutoff error.
Choosing C proportional to R⁻¹ gives an R⁻² bound for the squared norm. -/
theorem linearizedHeightCutoffSource_sq_integral
    (χ V U : ℝ → ℝ) {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hχ : ContDiff ℝ 4 χ) (hV : ContDiff ℝ 3 V) (hU : Continuous U)
    (h₁ : ∀ x, |deriv χ x| ≤ C) (h₂ : ∀ x, |iteratedDeriv 2 χ x| ≤ C)
    (h₃ : ∀ x, |iteratedDeriv 3 χ x| ≤ C) (h₄ : ∀ x, |iteratedDeriv 4 χ x| ≤ C)
    (hu : ∀ x, |U x| ≤ L)
    (hv₀ : Integrable (fun x => (V x)^2) volume)
    (hv₁ : Integrable (fun x => (deriv V x)^2) volume)
    (hv₂ : Integrable (fun x => (iteratedDeriv 2 V x)^2) volume)
    (hv₃ : Integrable (fun x => (iteratedDeriv 3 V x)^2) volume) :
    let E := linearizedHeightCutoffSource χ V U
    Integrable (fun x => (E x)^2) volume ∧
      (∫ x, (E x)^2) ≤ 4*C^2 *
        (16*(∫ x, (iteratedDeriv 3 V x)^2) +
         36*(∫ x, (iteratedDeriv 2 V x)^2) +
         36*(∫ x, (deriv V x)^2) +
         (2+L)^2*(∫ x, (V x)^2)) := by
  dsimp only
  let E := linearizedHeightCutoffSource χ V U
  let D := fun x => 4*C^2 * (16*(iteratedDeriv 3 V x)^2 +
    36*(iteratedDeriv 2 V x)^2 + 36*(deriv V x)^2 + (2+L)^2*(V x)^2)
  have hD : Integrable D volume :=
    ((((hv₃.const_mul 16).add (hv₂.const_mul 36)).add (hv₁.const_mul 36)).add
      (hv₀.const_mul ((2+L)^2))).const_mul _
  have hDom (x : ℝ) : (E x)^2 ≤ D x := by
    have hh := linearizedHeightCutoffSource_abs_le χ V U x hC hL
      (h₁ x) (h₂ x) (h₃ x) (h₄ x) (hu x)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs, mul_pow] at hsq
    apply hsq.trans
    dsimp only [D]
    rw [show 4 * C^2 = C^2 * 4 by ring, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
    let a := 4 * |iteratedDeriv 3 V x|
    let b := 6 * |iteratedDeriv 2 V x|
    let c := 6 * |deriv V x|
    let d := (2+L) * |V x|
    have h4 : (a+b+c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
      nlinarith only [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (a-d),
        sq_nonneg (b-c), sq_nonneg (b-d), sq_nonneg (c-d)]
    refine h4.trans_eq ?_
    dsimp only [a,b,c,d]
    simp only [mul_pow, sq_abs]
    ring
  have hE : Continuous E := by
    dsimp only [E, linearizedHeightCutoffSource]
    have hχj (j : ℕ) (hj : j ≤ 4) : Continuous (iteratedDeriv j χ) :=
      ContDiff.continuous_iteratedDeriv j hχ (by exact_mod_cast hj)
    have hVj (j : ℕ) (hj : j ≤ 3) : Continuous (iteratedDeriv j V) :=
      ContDiff.continuous_iteratedDeriv j hV (by exact_mod_cast hj)
    have hχ₁ : Continuous (deriv χ) := by simpa only [iteratedDeriv_one] using hχj 1 (by decide)
    have hV₁ : Continuous (deriv V) := by simpa only [iteratedDeriv_one] using hVj 1 (by decide)
    exact (((continuous_const.mul hχ₁).mul (hVj 3 (by decide))).add
      ((continuous_const.mul (hχj 2 (by decide))).mul (hVj 2 (by decide)))).add
      (((continuous_const.mul (hχj 3 (by decide))).add (continuous_const.mul hχ₁)).mul hV₁) |>.add
      ((((hχj 4 (by decide)).add (hχj 2 (by decide))).add (hU.mul hχ₁)).mul hV.continuous)
  have hi : Integrable (fun x => (E x)^2) volume := hD.mono'
    (hE.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => by
      have hh := hDom x
      rwa [Real.norm_of_nonneg (sq_nonneg (E x))])
  refine ⟨hi, (integral_mono hi hD hDom).trans_eq ?_⟩
  let d₃ := fun x => 16*(iteratedDeriv 3 V x)^2
  let d₂ := fun x => 36*(iteratedDeriv 2 V x)^2
  let d₁ := fun x => 36*(deriv V x)^2
  let d₀ := fun x => (2+L)^2*(V x)^2
  have i₃ : Integrable d₃ volume := hv₃.const_mul _
  have i₂ : Integrable d₂ volume := hv₂.const_mul _
  have i₁ : Integrable d₁ volume := hv₁.const_mul _
  have i₀ : Integrable d₀ volume := hv₀.const_mul _
  have hsum : (∫ x, d₃ x + d₂ x + d₁ x + d₀ x) =
      (∫ x, d₃ x) + (∫ x, d₂ x) + (∫ x, d₁ x) + ∫ x, d₀ x := by
    calc
      _ = (∫ x, d₃ x + d₂ x + d₁ x) + ∫ x, d₀ x := integral_add ((i₃.add i₂).add i₁) i₀
      _ = ((∫ x, d₃ x + d₂ x) + ∫ x, d₁ x) + ∫ x, d₀ x :=
        congrArg (· + (∫ x, d₀ x)) (integral_add (i₃.add i₂) i₁)
      _ = _ := congrArg (fun y => y + (∫ x, d₁ x) + ∫ x, d₀ x) (integral_add i₃ i₂)
  change (∫ x, 4*C^2 * (d₃ x + d₂ x + d₁ x + d₀ x)) = _
  rw [integral_const_mul, hsum]
  simp only [d₀, d₁, d₂, d₃, integral_const_mul]


end KS.Stability
