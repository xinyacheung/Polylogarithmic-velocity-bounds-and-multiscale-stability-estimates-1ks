module

public import KS.Foundations.L2Distribution
public import Mathlib.Analysis.Distribution.FourierMultiplier

/-! # Bounded multipliers on actual L² and their tempered-distribution meaning -/

@[expose] public section
noncomputable section
open MeasureTheory SchwartzMap FourierTransform Filter
open scoped ENNReal NNReal

namespace KS

def boundedL2Multiplier (q : ℝ → ℂ) (hq : MemLp q ∞ (volume : Measure ℝ)) : L2 →L[ℂ] L2 :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 (hq.toLp q)

theorem coeFn_boundedL2Multiplier (q : ℝ → ℂ) (hq : MemLp q ∞ (volume : Measure ℝ))
    (f : L2) : boundedL2Multiplier q hq f =ᵐ[volume] fun ω => q ω * f ω := by
  apply ((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (hq.toLp q) f).trans
  filter_upwards [hq.coeFn_toLp] with ω hω
  simp only [ContinuousLinearMap.mul_apply', hω]

theorem norm_boundedL2Multiplier_apply_le (q : ℝ → ℂ) (hq : MemLp q ∞ (volume : Measure ℝ))
    (C : ℝ) (hC : ∀ ω, ‖q ω‖ ≤ C) (f : L2) :
    ‖boundedL2Multiplier q hq f‖ ≤ C * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coeFn_boundedL2Multiplier q hq f] with ω hω
  simpa only [hω, norm_mul] using
    mul_le_mul_of_nonneg_right (hC ω) (norm_nonneg (f ω))

theorem boundedL2Multiplier_toDistribution (q : ℝ → ℂ)
    (hq : MemLp q ∞ (volume : Measure ℝ)) (hqt : q.HasTemperateGrowth) (f : L2) :
    (boundedL2Multiplier q hq f : 𝓢'(ℝ, ℂ)) =
      TemperedDistribution.smulLeftCLM ℂ q (f : 𝓢'(ℝ, ℂ)) := by
  ext φ
  simp only [Lp.toTemperedDistribution_apply, TemperedDistribution.smulLeftCLM_apply_apply,
    SchwartzMap.smulLeftCLM_apply_apply hqt, smul_eq_mul]
  apply integral_congr_ae
  filter_upwards [coeFn_boundedL2Multiplier q hq f] with ω hω
  simp only [hω, mul_assoc, mul_left_comm]

def boundedFourierMultiplier (q : ℝ → ℂ) (hq : MemLp q ∞ (volume : Measure ℝ)) : L2 →L[ℂ] L2 :=
  fourierL2.symm.toLinearIsometry.toContinuousLinearMap ∘L boundedL2Multiplier q hq ∘L
    fourierL2.toLinearIsometry.toContinuousLinearMap

theorem boundedFourierMultiplier_apply (q : ℝ → ℂ) (hq : MemLp q ∞ (volume : Measure ℝ))
    (f : L2) : boundedFourierMultiplier q hq f = fourierL2.symm (boundedL2Multiplier q hq (fourierL2 f)) := rfl

theorem fourierL2_boundedFourierMultiplier (q : ℝ → ℂ)
    (hq : MemLp q ∞ (volume : Measure ℝ)) (f : L2) :
    fourierL2 (boundedFourierMultiplier q hq f) = boundedL2Multiplier q hq (fourierL2 f) :=
  fourierL2.apply_symm_apply _

theorem coeFn_fourierL2_boundedFourierMultiplier (q : ℝ → ℂ)
    (hq : MemLp q ∞ (volume : Measure ℝ)) (f : L2) :
    fourierL2 (boundedFourierMultiplier q hq f) =ᵐ[volume] fun ω => q ω * fourierL2 f ω := by
  rw [fourierL2_boundedFourierMultiplier]

  exact coeFn_boundedL2Multiplier q hq (fourierL2 f)

theorem norm_boundedFourierMultiplier_apply_le (q : ℝ → ℂ)
    (hq : MemLp q ∞ (volume : Measure ℝ)) (C : ℝ) (hC : ∀ ω, ‖q ω‖ ≤ C) (f : L2) :
    ‖boundedFourierMultiplier q hq f‖ ≤ C * ‖f‖ := by
  simpa only [boundedFourierMultiplier_apply, LinearIsometryEquiv.norm_map] using
    norm_boundedL2Multiplier_apply_le q hq C hC (fourierL2 f)

theorem boundedFourierMultiplier_toDistribution (q : ℝ → ℂ)
    (hq : MemLp q ∞ (volume : Measure ℝ)) (hqt : q.HasTemperateGrowth) (f : L2) :
    (boundedFourierMultiplier q hq f : 𝓢'(ℝ, ℂ)) =
      TemperedDistribution.fourierMultiplierCLM ℂ q (f : 𝓢'(ℝ, ℂ)) := by
  rw [boundedFourierMultiplier_apply, fourierL2_symm_toTemperedDistribution,
    boundedL2Multiplier_toDistribution q hq hqt]
  simpa only [TemperedDistribution.fourierMultiplierCLM_apply, fourierL2] using!
    congrArg (fun V : 𝓢'(ℝ, ℂ) => 𝓕⁻ (TemperedDistribution.smulLeftCLM ℂ q V))
      (Lp.fourier_toTemperedDistribution_eq f).symm

end KS
