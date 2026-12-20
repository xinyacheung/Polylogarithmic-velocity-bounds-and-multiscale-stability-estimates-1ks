module

public import KS.Foundations.SchwartzTesting
public import KS.Semigroup.TimeKernel
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! # The time integral identity for the actual L² semigroup under a fixed Schwartz test -/

@[expose] public section
noncomputable section
open MeasureTheory SchwartzMap FourierTransform Filter
open scoped NNReal Topology

namespace KS

/-- The frequency integrand for the nonnegative semigroup, extended by the zero-time multiplier. -/
def schwartzTestFrequencyIntegrand (η : ℝ) (φ : Schwartz) (f : L2) (q ω : ℝ) : ℂ :=
  (𝓕⁻ φ : Schwartz) ω * (frequencyMultiplier η q.toNNReal ω * fourierL2 f ω)

theorem integrable_schwartzTestFrequencyIntegrand (η : ℝ) (φ : Schwartz) (f : L2) (q : ℝ) :
    Integrable (schwartzTestFrequencyIntegrand η φ f q) volume := by
  apply (integrable_schwartz_mul_L2 (𝓕⁻ φ) (multiplication η q.toNNReal (fourierL2 f))).congr
  filter_upwards [coeFn_multiplication η q.toNNReal (fourierL2 f)] with ω hω
  simp only [schwartzTestFrequencyIntegrand, hω]

theorem norm_schwartzTestFrequencyIntegrand_le (η : ℝ) (φ : Schwartz) (f : L2)
    (q M : ℝ) (hq : q ∈ Set.Ioo 0 M) (ω : ℝ) :
    ‖schwartzTestFrequencyIntegrand η φ f q ω‖ ≤ Real.exp (|1 / 4 - η| * M) *
      (‖(𝓕⁻ φ : Schwartz) ω‖ * ‖fourierL2 f ω‖) := by
  have hm : ‖frequencyMultiplier η q.toNNReal ω‖ ≤ Real.exp (|1 / 4 - η| * M) :=
    (norm_frequencyMultiplier_le η q.toNNReal ω).trans (by
      rw [Real.coe_toNNReal _ hq.1.le]
      exact Real.exp_le_exp.mpr (mul_le_abs_mul_bound (1 / 4 - η) q M hq.1.le hq.2.le))
  calc
    ‖schwartzTestFrequencyIntegrand η φ f q ω‖ =
        ‖frequencyMultiplier η q.toNNReal ω‖ * (‖(𝓕⁻ φ : Schwartz) ω‖ * ‖fourierL2 f ω‖) := by
      simp only [schwartzTestFrequencyIntegrand, norm_mul, mul_left_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right hm (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem hasDerivAt_schwartzTestFrequencyIntegrand (η : ℝ) (φ : Schwartz) (f : L2)
    (q ω : ℝ) (hq : 0 < q) :
    HasDerivAt (fun x => schwartzTestFrequencyIntegrand η φ f x ω)
      (schwartzTestFrequencyIntegrand η (schwartzLinear η φ) f q ω) q := by
  let rate : ℝ := -linearSymbol η (2 * Real.pi * ω)
  have hfreq (x : ℝ) (hx : 0 ≤ x) :
      frequencyMultiplier η x.toNNReal ω = (Real.exp (rate * x) : ℂ) := by
    rw [frequencyMultiplier_eq_exp_symbol, Real.coe_toNNReal _ hx]
    exact congrArg (fun a : ℝ => (Real.exp a : ℂ)) (by
      dsimp [rate]
      ring)
  have hreal : HasDerivAt (fun x : ℝ => Real.exp (rate * x)) (Real.exp (rate * q) * rate) q := by
    simpa only [id, mul_one] using ((hasDerivAt_id q).const_mul rate).exp
  have hraw := ((hreal.ofReal_comp).mul_const (fourierL2 f ω)).const_mul ((𝓕⁻ φ : Schwartz) ω)
  have hvalue : schwartzTestFrequencyIntegrand η (schwartzLinear η φ) f q ω =
      (𝓕⁻ φ : Schwartz) ω * (((Real.exp (rate * q) * rate : ℝ) : ℂ) * fourierL2 f ω) := by
    simp only [schwartzTestFrequencyIntegrand, fourierInv_schwartzLinear, hfreq q hq.le,
      Complex.ofReal_mul, rate, Complex.ofReal_neg]
    ring
  rw [hvalue]
  apply hraw.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hq] with x hx
  simp only [schwartzTestFrequencyIntegrand, hfreq x hx.le]

theorem hasDerivAt_schwartzTestL2_evolution (η : ℝ) (φ : Schwartz) (f : L2)
    (q : ℝ) (hq : 0 < q) :
    HasDerivAt (fun x : ℝ => schwartzTestL2 φ (evolution η x.toNNReal f))
      (schwartzTestL2 (schwartzLinear η φ) (evolution η q.toNNReal f)) q := by
  let M := q + 1
  let ψ := schwartzLinear η φ
  have hset : Set.Ioo 0 M ∈ 𝓝 q := Ioo_mem_nhds hq (lt_add_of_pos_right q zero_lt_one)
  have hbound : Integrable (fun ω : ℝ => Real.exp (|1 / 4 - η| * M) *
      (‖(𝓕⁻ ψ : Schwartz) ω‖ * ‖fourierL2 f ω‖)) volume := by
    simpa only [norm_mul] using
      ((integrable_schwartz_mul_L2 (𝓕⁻ ψ) (fourierL2 f)).norm.const_mul
        (Real.exp (|1 / 4 - η| * M)))
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := schwartzTestFrequencyIntegrand η φ f) (F' := schwartzTestFrequencyIntegrand η ψ f) hset
    (Eventually.of_forall fun x => (integrable_schwartzTestFrequencyIntegrand η φ f x).aestronglyMeasurable)
    (integrable_schwartzTestFrequencyIntegrand η φ f q)
    (integrable_schwartzTestFrequencyIntegrand η ψ f q).aestronglyMeasurable
    (Eventually.of_forall fun ω x hx => norm_schwartzTestFrequencyIntegrand_le η ψ f x M hx ω)
    hbound
    (Eventually.of_forall fun ω x hx => hasDerivAt_schwartzTestFrequencyIntegrand η φ f x ω hx.1)).2
  have htest (θ : Schwartz) (x : ℝ) :
      schwartzTestL2 θ (evolution η x.toNNReal f) =
        ∫ ω : ℝ, schwartzTestFrequencyIntegrand η θ f x ω :=
    schwartzTestL2_evolution_fourier η x.toNNReal θ f
  rw [funext (htest φ), htest ψ q]
  exact hderiv

theorem schwartzTestL2_evolution_sub (η : ℝ) (φ : Schwartz) (f : L2) (r : ℝ≥0) :
    schwartzTestL2 φ (evolution η r f) - schwartzTestL2 φ f =
      ∫ q : ℝ in 0..(r : ℝ), schwartzTestL2 (schwartzLinear η φ) (evolution η q.toNNReal f) := by
  have hcont (θ : Schwartz) :
      Continuous (fun q : ℝ => schwartzTestL2 θ (evolution η q.toNNReal f)) :=
    (schwartzTestL2 θ).continuous.comp ((continuous_evolution η f).comp continuous_real_toNNReal)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (show (0 : ℝ) ≤ (r : ℝ) from r.property)
    (hcont φ).continuousOn
    (fun q hq => hasDerivAt_schwartzTestL2_evolution η φ f q hq.1)
    ((hcont (schwartzLinear η φ)).intervalIntegrable 0 (r : ℝ))
  have hcoe : (r : ℝ).toNNReal = r := Subtype.ext (Real.coe_toNNReal _ r.property)
  simpa only [hcoe, Real.toNNReal_zero, evolution_zero_apply] using h.symm

theorem schwartzTestL2_evolution_lag_sub (η : ℝ) (φ : Schwartz) (f : L2) (a b : ℝ) (hab : a ≤ b) :
    schwartzTestL2 φ (evolution η (b - a).toNNReal f) - schwartzTestL2 φ f =
      ∫ q : ℝ in a..b, schwartzTestL2 (schwartzLinear η φ) (evolution η (q - a).toNNReal f) := by
  rw [intervalIntegral.integral_comp_sub_right (fun r : ℝ =>
    schwartzTestL2 (schwartzLinear η φ) (evolution η r.toNNReal f)), sub_self]
  simpa only [Real.coe_toNNReal _ (sub_nonneg.mpr hab)] using
    schwartzTestL2_evolution_sub η φ f (b - a).toNNReal

end KS
