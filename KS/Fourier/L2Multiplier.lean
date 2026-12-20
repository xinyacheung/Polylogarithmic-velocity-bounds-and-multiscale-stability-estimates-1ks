module

public import KS.Fourier.LinearSymbol
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# The KS multiplier on actual complex L² classes

The Fourier frequency is Mathlib's `ω`, hence the angular symbol is evaluated
at `2 * Real.pi * ω`. Time belongs to `ℝ≥0`; the weight `η` is any real number.
The bounded multiplier is an L∞ class, and Hölder multiplication produces a
bounded complex-linear map on L²(ℝ, Lebesgue; ℂ). Representative formulas are a.e.
Strong continuity uses a local-in-time bound and dominated convergence for the
squared difference against a fixed L² vector. No operator-norm continuity is used.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace KS

/-- Complex L² on the real line with Lebesgue measure. -/
abbrev L2 : Type := Lp (α := ℝ) ℂ 2 volume

/-- KS multiplier in Mathlib's Fourier frequency, with nonnegative time. -/
def frequencyMultiplier (η : ℝ) (t : ℝ≥0) (ω : ℝ) : ℂ :=
  (linearMultiplier η (t : ℝ) (2 * Real.pi * ω) : ℂ)

theorem frequencyMultiplier_zero (η ω : ℝ) : frequencyMultiplier η 0 ω = 1 := by
  simp [frequencyMultiplier, linearMultiplier_zero]

theorem frequencyMultiplier_add (η : ℝ) (s t : ℝ≥0) (ω : ℝ) :
    frequencyMultiplier η (s + t) ω =
      frequencyMultiplier η s ω * frequencyMultiplier η t ω := by
  simp [frequencyMultiplier, linearMultiplier_add]

theorem continuous_frequencyMultiplier (η : ℝ) (t : ℝ≥0) :
    Continuous (frequencyMultiplier η t) := by
  unfold frequencyMultiplier linearMultiplier linearSymbol
  fun_prop

theorem continuous_frequencyMultiplier_time (η ω : ℝ) :
    Continuous (fun t : ℝ≥0 => frequencyMultiplier η t ω) := by
  unfold frequencyMultiplier linearMultiplier
  fun_prop

theorem norm_frequencyMultiplier_le (η : ℝ) (t : ℝ≥0) (ω : ℝ) :
    ‖frequencyMultiplier η t ω‖ ≤ Real.exp ((1 / 4 - η) * (t : ℝ)) := by
  simpa only [frequencyMultiplier, linearMultiplier, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _), neg_sub, NNReal.toReal] using
    linearMultiplier_le η (2 * Real.pi * ω) t.property

theorem frequencyMultiplier_memLp_top (η : ℝ) (t : ℝ≥0) :
    MemLp (frequencyMultiplier η t) ∞ (volume : Measure ℝ) :=
  memLp_top_of_bound (continuous_frequencyMultiplier η t).aestronglyMeasurable
    (Real.exp ((1 / 4 - η) * (t : ℝ)))
    (Eventually.of_forall (norm_frequencyMultiplier_le η t))

/-- The bounded multiplier as an actual a.e. equivalence class. -/
def multiplierLp (η : ℝ) (t : ℝ≥0) : Lp ℂ ∞ (volume : Measure ℝ) :=
  (frequencyMultiplier_memLp_top η t).toLp (frequencyMultiplier η t)

/-- Multiplication on L², constructed by Mathlib's Hölder bilinear map. -/
def multiplication (η : ℝ) (t : ℝ≥0) : L2 →L[ℂ] L2 :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 (multiplierLp η t)

/-- The defining formula is an a.e. equality of representatives. -/
theorem coeFn_multiplication (η : ℝ) (t : ℝ≥0) (g : L2) :
    multiplication η t g =ᵐ[volume] fun ω => frequencyMultiplier η t ω * g ω := by
  apply ((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (multiplierLp η t) g).trans
  filter_upwards [(frequencyMultiplier_memLp_top η t).coeFn_toLp] with ω hω
  simp only [ContinuousLinearMap.mul_apply', multiplierLp, hω]

theorem multiplication_zero_apply (η : ℝ) (g : L2) : multiplication η 0 g = g := by
  apply Lp.ext
  filter_upwards [coeFn_multiplication η 0 g] with ω hω
  simp only [hω, frequencyMultiplier_zero, one_mul]

theorem multiplication_add_apply (η : ℝ) (s t : ℝ≥0) (g : L2) :
    multiplication η (s + t) g = multiplication η s (multiplication η t g) := by
  apply Lp.ext
  filter_upwards [coeFn_multiplication η (s + t) g,
    coeFn_multiplication η s (multiplication η t g),
    coeFn_multiplication η t g] with ω hst hs ht
  simp only [hst, hs, ht, frequencyMultiplier_add, mul_assoc]

theorem norm_multiplication_apply_le (η : ℝ) (t : ℝ≥0) (g : L2) :
    ‖multiplication η t g‖ ≤ Real.exp ((1 / 4 - η) * (t : ℝ)) * ‖g‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coeFn_multiplication η t g] with ω hω
  simpa only [hω, norm_mul] using
    mul_le_mul_of_nonneg_right (norm_frequencyMultiplier_le η t ω) (norm_nonneg (g ω))

theorem norm_multiplication_le (η : ℝ) (t : ℝ≥0) :
    ‖multiplication η t‖ ≤ Real.exp ((1 / 4 - η) * (t : ℝ)) :=
  (multiplication η t).opNorm_le_bound (Real.exp_nonneg _)
    (norm_multiplication_apply_le η t)

/-- A frequency-uniform bound on a bounded nonnegative time interval. -/
theorem norm_frequencyMultiplier_le_on (η : ℝ) (T t : ℝ≥0)
    (ht : (t : ℝ) ≤ (T : ℝ)) (ω : ℝ) :
    ‖frequencyMultiplier η t ω‖ ≤ Real.exp (|1 / 4 - η| * (T : ℝ)) :=
  (norm_frequencyMultiplier_le η t ω).trans (Real.exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_right (le_abs_self _) t.property).trans
      (mul_le_mul_of_nonneg_left ht (abs_nonneg _))))

/-- The real inner product identifies the complex L² norm square with its integral. -/
theorem l2_norm_sq_eq_integral (g : L2) :
    ‖g‖ ^ 2 = ∫ ω : ℝ, ‖g ω‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]

/-- Pointwise squared difference used only inside spatial integrals. -/
def differenceIntegrand (η : ℝ) (g : L2) (t₀ t : ℝ≥0) (ω : ℝ) : ℝ :=
  ‖frequencyMultiplier η t ω * g ω - frequencyMultiplier η t₀ ω * g ω‖ ^ 2

theorem multiplication_sub_norm_sq (η : ℝ) (g : L2) (t₀ t : ℝ≥0) :
    ‖multiplication η t g - multiplication η t₀ g‖ ^ 2 =
      ∫ ω : ℝ, differenceIntegrand η g t₀ t ω := by
  rw [l2_norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (multiplication η t g) (multiplication η t₀ g),
    coeFn_multiplication η t g, coeFn_multiplication η t₀ g] with ω hsub ht ht₀
  simp only [hsub, Pi.sub_apply, ht, ht₀, differenceIntegrand]

theorem norm_differenceIntegrand_le (η : ℝ) (g : L2) (t₀ t : ℝ≥0) (C : ℝ)
    (h₀ : ∀ ω, ‖frequencyMultiplier η t₀ ω‖ ≤ C)
    (ht : ∀ ω, ‖frequencyMultiplier η t ω‖ ≤ C) (ω : ℝ) :
    ‖differenceIntegrand η g t₀ t ω‖ ≤ (2 * C) ^ 2 * ‖g ω‖ ^ 2 := by
  have h := norm_sub_le (frequencyMultiplier η t ω * g ω)
    (frequencyMultiplier η t₀ ω * g ω)
  simp only [norm_mul] at h
  have hdiff : ‖frequencyMultiplier η t ω * g ω - frequencyMultiplier η t₀ ω * g ω‖ ≤
      2 * C * ‖g ω‖ := by
    nlinarith [mul_le_mul_of_nonneg_right (ht ω) (norm_nonneg (g ω)),
      mul_le_mul_of_nonneg_right (h₀ ω) (norm_nonneg (g ω))]
  simpa only [differenceIntegrand, Real.norm_of_nonneg (sq_nonneg _), mul_pow] using
    pow_le_pow_left₀ (norm_nonneg _) hdiff 2

theorem aestronglyMeasurable_differenceIntegrand (η : ℝ) (g : L2) (t₀ t : ℝ≥0) :
    AEStronglyMeasurable (differenceIntegrand η g t₀ t) volume :=
  (((continuous_frequencyMultiplier η t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)).sub
    ((continuous_frequencyMultiplier η t₀).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable g))).norm.pow 2

theorem continuous_differenceIntegrand_time (η : ℝ) (g : L2) (t₀ : ℝ≥0) (ω : ℝ) :
    Continuous (fun t => differenceIntegrand η g t₀ t ω) :=
  (((continuous_frequencyMultiplier_time η ω).mul_const (g ω)).sub continuous_const).norm.pow 2

theorem continuousAt_integral_differenceIntegrand (η : ℝ) (g : L2) (t₀ : ℝ≥0) :
    ContinuousAt (fun t => ∫ ω : ℝ, differenceIntegrand η g t₀ t ω) t₀ := by
  let C := Real.exp (|1 / 4 - η| * ((t₀ + 1 : ℝ≥0) : ℝ))
  apply continuousAt_of_dominated
    (bound := fun ω => (2 * C) ^ 2 * ‖g ω‖ ^ 2)
    (Eventually.of_forall (aestronglyMeasurable_differenceIntegrand η g t₀)) ?_
    ((Lp.memLp g).norm.integrable_sq.const_mul ((2 * C) ^ 2))
    (Eventually.of_forall fun ω => (continuous_differenceIntegrand_time η g t₀ ω).continuousAt)
  filter_upwards [eventually_lt_nhds (lt_add_of_pos_right t₀ zero_lt_one)] with t ht
  exact Eventually.of_forall (norm_differenceIntegrand_le η g t₀ t C
    (norm_frequencyMultiplier_le_on η (t₀ + 1) t₀
      (NNReal.coe_le_coe.mpr (le_add_of_nonneg_right zero_le_one)))
    (norm_frequencyMultiplier_le_on η (t₀ + 1) t (NNReal.coe_le_coe.mpr ht.le)))

/-- Strong continuity on the nonnegative time axis, for every real weight. -/
theorem continuous_multiplication (η : ℝ) (g : L2) :
    Continuous (fun t : ℝ≥0 => multiplication η t g) := by
  apply continuous_iff_continuousAt.mpr
  intro t₀
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [← multiplication_sub_norm_sq, Real.sqrt_sq (norm_nonneg _),
    sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), Real.sqrt_zero] using
    Filter.Tendsto.sqrt (continuousAt_integral_differenceIntegrand η g t₀)

end KS
