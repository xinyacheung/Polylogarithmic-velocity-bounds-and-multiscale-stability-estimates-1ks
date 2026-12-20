module

public import KS.Fourier.QuarticBounds
public import KS.Foundations.L2Distribution

/-!
# Actual positive-time L¹ to L² endpoint operators

The frequency products use the actual bounded continuous L¹ Fourier transform.
Both outputs use the production inverse L² Fourier isometry. The one-derivative
endpoint is identified with the actual spatial distribution derivative.
-/

@[expose] public section
noncomputable section

open MeasureTheory SchwartzMap FourierTransform Filter LineDeriv
open scoped NNReal ENNReal BoundedContinuousFunction

namespace KS

theorem memLp_mul_fourierL1 (q : L2) (f : L1) :
    MemLp (fun ω : ℝ => q ω * fourierL1 f ω) 2 volume :=
  (Lp.memLp q).mul (fourierL1 f).memLp_top

def fourierProduct (q : L2) (f : L1) : L2 :=
  (memLp_mul_fourierL1 q f).toLp (fun ω => q ω * fourierL1 f ω)

theorem coeFn_fourierProduct (q : L2) (f : L1) :
    fourierProduct q f =ᵐ[volume] fun ω => q ω * fourierL1 f ω :=
  (memLp_mul_fourierL1 q f).coeFn_toLp

theorem norm_fourierProduct_le (q : L2) (f : L1) :
    ‖fourierProduct q f‖ ≤ ‖q‖ * ‖f‖ := by
  rw [mul_comm ‖q‖ ‖f‖]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coeFn_fourierProduct q f] with ω hω
  simpa only [hω, norm_mul, mul_comm] using
    mul_le_mul_of_nonneg_left (norm_fourierL1_apply_le f ω) (norm_nonneg (q ω))

theorem fourierProduct_add (q : L2) (f g : L1) :
    fourierProduct q (f + g) = fourierProduct q f + fourierProduct q g := by
  apply Lp.ext
  filter_upwards [coeFn_fourierProduct q (f + g), coeFn_fourierProduct q f,
    coeFn_fourierProduct q g, Lp.coeFn_add (fourierProduct q f) (fourierProduct q g)] with ω hfg hf hg ha
  simp only [hfg, ha, Pi.add_apply, hf, hg, map_add, BoundedContinuousFunction.coe_add, mul_add]

theorem fourierProduct_smul (q : L2) (c : ℂ) (f : L1) :
    fourierProduct q (c • f) = c • fourierProduct q f := by
  apply Lp.ext
  filter_upwards [coeFn_fourierProduct q (c • f), coeFn_fourierProduct q f,
    Lp.coeFn_smul c (fourierProduct q f)] with ω hcf hf hs
  simp only [hcf, hs, Pi.smul_apply, hf, map_smul, BoundedContinuousFunction.coe_smul,
    smul_eq_mul, mul_left_comm]

def fourierProductCLM (q : L2) : L1 →L[ℂ] L2 :=
  LinearMap.mkContinuous
    { toFun := fourierProduct q
      map_add' := fourierProduct_add q
      map_smul' := fourierProduct_smul q }
    ‖q‖ (norm_fourierProduct_le q)

theorem fourierProductCLM_apply (q : L2) (f : L1) :
    fourierProductCLM q f = fourierProduct q f := rfl

/-- The zero-order endpoint, defined only with a proof of positive time. -/
def endpoint0 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) : L1 →L[ℂ] L2 :=
  fourierL2.symm.toLinearIsometry.toContinuousLinearMap ∘L
    fourierProductCLM (smoothingMultiplier0 η t ht)

/-- The first-derivative endpoint; its actual distribution meaning is proved below. -/
def endpoint1 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) : L1 →L[ℂ] L2 :=
  fourierL2.symm.toLinearIsometry.toContinuousLinearMap ∘L
    fourierProductCLM (smoothingMultiplier1 η t ht)

theorem endpoint0_apply (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L1) :
    endpoint0 η t ht f = fourierL2.symm (fourierProduct (smoothingMultiplier0 η t ht) f) := rfl

theorem endpoint1_apply (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L1) :
    endpoint1 η t ht f = fourierL2.symm (fourierProduct (smoothingMultiplier1 η t ht) f) := rfl

theorem fourierL2_endpoint0 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L1) :
    fourierL2 (endpoint0 η t ht f) = fourierProduct (smoothingMultiplier0 η t ht) f :=
  fourierL2.apply_symm_apply _

theorem fourierL2_endpoint1 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L1) :
    fourierL2 (endpoint1 η t ht f) = fourierProduct (smoothingMultiplier1 η t ht) f :=
  fourierL2.apply_symm_apply _

theorem coeFn_fourierL2_endpoint0 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L1) :
    fourierL2 (endpoint0 η t ht f) =ᵐ[volume]
      fun ω => frequencyMultiplier η t ω * fourierL1 f ω := by
  rw [fourierL2_endpoint0]
  exact (coeFn_fourierProduct _ f).trans
    ((coeFn_smoothingMultiplier0 η t ht).mono (fun ω hω => congrArg (· * fourierL1 f ω) hω))

theorem coeFn_fourierL2_endpoint1 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L1) :
    fourierL2 (endpoint1 η t ht f) =ᵐ[volume]
      fun ω => derivativeFrequencyMultiplier η t ω * fourierL1 f ω := by
  rw [fourierL2_endpoint1]
  exact (coeFn_fourierProduct _ f).trans
    ((coeFn_smoothingMultiplier1 η t ht).mono (fun ω hω => congrArg (· * fourierL1 f ω) hω))

theorem norm_endpoint0_apply_le (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L1) :
    ‖endpoint0 η t ht f‖ ≤ smoothingConstant0 *
      Real.exp ((1 / 2 - η) * (t : ℝ)) * (t : ℝ) ^ (-(1 / 8 : ℝ)) * ‖f‖ := by
  rw [endpoint0_apply, LinearIsometryEquiv.norm_map]
  exact (norm_fourierProduct_le _ f).trans
    (mul_le_mul_of_nonneg_right (norm_smoothingMultiplier0_le η t ht) (norm_nonneg f))

theorem norm_endpoint1_apply_le (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L1) :
    ‖endpoint1 η t ht f‖ ≤ smoothingConstant1 *
      Real.exp ((1 / 2 - η) * (t : ℝ)) * (t : ℝ) ^ (-(3 / 8 : ℝ)) * ‖f‖ := by
  rw [endpoint1_apply, LinearIsometryEquiv.norm_map]
  exact (norm_fourierProduct_le _ f).trans
    (mul_le_mul_of_nonneg_right (norm_smoothingMultiplier1_le η t ht) (norm_nonneg f))

theorem norm_endpoint0_le (η : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    ‖endpoint0 η t ht‖ ≤ smoothingConstant0 *
      Real.exp ((1 / 2 - η) * (t : ℝ)) * (t : ℝ) ^ (-(1 / 8 : ℝ)) :=
  (endpoint0 η t ht).opNorm_le_bound
    (mul_nonneg (mul_nonneg smoothingConstant0_pos.le (Real.exp_nonneg _))
      (Real.rpow_nonneg (x := (t : ℝ)) t.property _))
    (norm_endpoint0_apply_le η t ht)

theorem norm_endpoint1_le (η : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    ‖endpoint1 η t ht‖ ≤ smoothingConstant1 *
      Real.exp ((1 / 2 - η) * (t : ℝ)) * (t : ℝ) ^ (-(3 / 8 : ℝ)) :=
  (endpoint1 η t ht).opNorm_le_bound
    (mul_nonneg (mul_nonneg smoothingConstant1_pos.le (Real.exp_nonneg _))
      (Real.rpow_nonneg (x := (t : ℝ)) t.property _))
    (norm_endpoint1_apply_le η t ht)

/-- On common L¹/L² data, the zero-order endpoint is the production evolution. -/
theorem endpoint0_eq_evolution (η : ℝ) (t : ℝ≥0) (ht : 0 < t)
    (f₁ : L1) (f₂ : L2) (hf : (f₁ : ℝ → ℂ) =ᵐ[volume] f₂) :
    endpoint0 η t ht f₁ = evolution η t f₂ := by
  apply fourierL2.injective
  rw [fourierL2_evolution]
  apply Lp.ext
  filter_upwards [coeFn_fourierL2_endpoint0 η t ht f₁,
    coeFn_multiplication η t (fourierL2 f₂), coeFn_fourierL1_eq_fourierL2 f₁ f₂ hf]
    with ω h₀ h₂ hF
  simp only [h₀, h₂, hF]

/-- This is the actual spatial derivative in tempered distributions, for every L¹ input. -/
theorem endpoint_distribution_derivative (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L1) :
    ∂_{(1 : ℝ)} (endpoint0 η t ht f : 𝓢'(ℝ, ℂ)) =
      (endpoint1 η t ht f : 𝓢'(ℝ, ℂ)) := by
  rw [endpoint0_apply, endpoint1_apply]
  apply distribution_derivative_fourierL2_symm
  filter_upwards [coeFn_fourierProduct (smoothingMultiplier0 η t ht) f,
    coeFn_fourierProduct (smoothingMultiplier1 η t ht) f,
    coeFn_smoothingMultiplier0 η t ht, coeFn_smoothingMultiplier1 η t ht]
    with ω h₀ h₁ hq₀ hq₁
  simp only [h₀, h₁, hq₀, hq₁, derivativeFrequencyMultiplier,
    Complex.ofReal_mul, Complex.ofReal_ofNat, mul_assoc, mul_left_comm, mul_comm]

theorem endpoint_derivative_test_integral (η : ℝ) (t : ℝ≥0) (ht : 0 < t)
    (f : L1) (φ : Schwartz) :
    (∫ x : ℝ, φ x * endpoint1 η t ht f x) =
      -(∫ x : ℝ, schwartzDerivative 1 φ x * endpoint0 η t ht f x) := by
  simpa only [distribution_derivative_apply, Lp.toTemperedDistribution_apply, smul_eq_mul]
    using (congrArg (fun U : 𝓢'(ℝ, ℂ) => U φ)
      (endpoint_distribution_derivative η t ht f)).symm

/-- The first endpoint agrees with evolving the actual Schwartz derivative. -/
theorem endpoint1_schwartz_eq_evolution (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (φ : Schwartz) :
    endpoint1 η t ht (φ.toLp 1 volume) =
      evolution η t ((schwartzDerivative 1 φ).toLp 2 volume) := by
  apply fourierL2.injective
  rw [fourierL2_evolution]
  apply Lp.ext
  filter_upwards [coeFn_fourierL2_endpoint1 η t ht (φ.toLp 1 volume),
    coeFn_multiplication η t (fourierL2 ((schwartzDerivative 1 φ).toLp 2 volume)),
    coeFn_fourierL2_toLp (schwartzDerivative 1 φ)] with ω h₁ hm hD
  simp only [h₁, hm, hD, congrFun (fourierL1_toLp φ) ω, fourier_schwartzDerivative, pow_one,
    derivativeFrequencyMultiplier, Complex.ofReal_mul, Complex.ofReal_ofNat,
    mul_assoc, mul_left_comm, mul_comm]

end KS
