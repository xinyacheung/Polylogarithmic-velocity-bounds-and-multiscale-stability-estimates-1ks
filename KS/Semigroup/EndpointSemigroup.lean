module

public import KS.Semigroup.EndpointReal
import Mathlib.Tactic.Ring

/-! # Actual Fourier endpoint propagation and the linear time-weight identities -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped NNReal Topology

namespace KS

theorem evolution_endpoint1 (η : ℝ) (t s : ℝ≥0) (hs : 0 < s) (g : L1) :
    evolution η t (endpoint1 η s hs g) =
      endpoint1 η (t + s) (add_pos_of_nonneg_of_pos zero_le hs) g := by
  apply fourierL2.injective
  rw [fourierL2_evolution]
  apply Lp.ext
  filter_upwards [coeFn_multiplication η t (fourierL2 (endpoint1 η s hs g)),
    coeFn_fourierL2_endpoint1 η s hs g,
    coeFn_fourierL2_endpoint1 η (t + s) (add_pos_of_nonneg_of_pos zero_le hs) g]
    with ω hm hₛ hₜ
  simp only [hm, hₛ, hₜ, derivativeFrequencyMultiplier, frequencyMultiplier_add,
    mul_assoc, mul_left_comm, mul_comm]

theorem evolution_endpoint0 (η : ℝ) (t s : ℝ≥0) (hs : 0 < s) (g : L1) :
    evolution η t (endpoint0 η s hs g) =
      endpoint0 η (t + s) (add_pos_of_nonneg_of_pos zero_le hs) g := by
  apply fourierL2.injective
  rw [fourierL2_evolution]
  apply Lp.ext
  filter_upwards [coeFn_multiplication η t (fourierL2 (endpoint0 η s hs g)),
    coeFn_fourierL2_endpoint0 η s hs g,
    coeFn_fourierL2_endpoint0 η (t + s) (add_pos_of_nonneg_of_pos zero_le hs) g]
    with ω hm hₛ hₜ
  simp only [hm, hₛ, hₜ, frequencyMultiplier_add, mul_assoc]

theorem linearMultiplier_weight (η t ξ : ℝ) :
    linearMultiplier η t ξ = Real.exp (-η * t) * linearMultiplier 0 t ξ := by
  unfold linearMultiplier linearSymbol
  rw [← Real.exp_add]
  exact congrArg Real.exp (by ring)

theorem frequencyMultiplier_weight (η : ℝ) (t : ℝ≥0) (ω : ℝ) :
    frequencyMultiplier η t ω = (Real.exp (-η * (t : ℝ)) : ℂ) * frequencyMultiplier 0 t ω := by
  simp only [frequencyMultiplier, linearMultiplier_weight η (t : ℝ), Complex.ofReal_mul]

theorem derivativeFrequencyMultiplier_weight (η : ℝ) (t : ℝ≥0) (ω : ℝ) :
    derivativeFrequencyMultiplier η t ω =
      (Real.exp (-η * (t : ℝ)) : ℂ) * derivativeFrequencyMultiplier 0 t ω := by
  simp only [derivativeFrequencyMultiplier, frequencyMultiplier_weight η t,
    mul_assoc, mul_left_comm, mul_comm]

theorem fourierL2_real_smul (c : ℝ) (f : L2) : fourierL2 (c • f) = c • fourierL2 f :=
  fourierL2.toLinearIsometry.toContinuousLinearMap.map_smul_of_tower c f

theorem evolution_weight (η : ℝ) (t : ℝ≥0) (f : L2) :
    evolution η t f = Real.exp (-η * (t : ℝ)) • evolution 0 t f := by
  apply fourierL2.injective
  simp only [fourierL2_real_smul, fourierL2_evolution]
  apply Lp.ext
  filter_upwards [coeFn_multiplication η t (fourierL2 f), coeFn_multiplication 0 t (fourierL2 f),
    Lp.coeFn_smul (Real.exp (-η * (t : ℝ))) (multiplication 0 t (fourierL2 f))]
    with ω hη h₀ hsmul
  simp only [hη, hsmul, Pi.smul_apply, h₀, frequencyMultiplier_weight η t,
    RCLike.real_smul_eq_coe_mul, mul_assoc]
  rfl

theorem endpoint1_weight (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (g : L1) :
    endpoint1 η t ht g = Real.exp (-η * (t : ℝ)) • endpoint1 0 t ht g := by
  apply fourierL2.injective
  rw [fourierL2_real_smul]
  apply Lp.ext
  filter_upwards [coeFn_fourierL2_endpoint1 η t ht g, coeFn_fourierL2_endpoint1 0 t ht g,
    Lp.coeFn_smul (Real.exp (-η * (t : ℝ))) (fourierL2 (endpoint1 0 t ht g))]
    with ω hη h₀ hsmul
  simp only [hη, hsmul, Pi.smul_apply, h₀, derivativeFrequencyMultiplier_weight η t,
    RCLike.real_smul_eq_coe_mul, mul_assoc]
  rfl

theorem endpoint0_weight (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (g : L1) :
    endpoint0 η t ht g = Real.exp (-η * (t : ℝ)) • endpoint0 0 t ht g := by
  apply fourierL2.injective
  rw [fourierL2_real_smul]
  apply Lp.ext
  filter_upwards [coeFn_fourierL2_endpoint0 η t ht g, coeFn_fourierL2_endpoint0 0 t ht g,
    Lp.coeFn_smul (Real.exp (-η * (t : ℝ))) (fourierL2 (endpoint0 0 t ht g))]
    with ω hη h₀ hsmul
  simp only [hη, hsmul, Pi.smul_apply, h₀, frequencyMultiplier_weight η t,
    RCLike.real_smul_eq_coe_mul, mul_assoc]
  rfl

end KS
