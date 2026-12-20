module

public import KS.Fourier.L2Multiplier
public import Mathlib.Analysis.Fourier.LpSpace

/-!
# Strongly continuous KS linear evolution on complex L²(ℝ)

This is Fourier conjugation of the concrete multiplier constructed in
`KS.Fourier.L2Multiplier`. The transform is Mathlib's actual L² Fourier linear
isometry equivalence. Its frequency convention uses `exp (-2π i x ω)`, so
the multiplier contains the angular frequency `2π ω`.

The results concern complex L² classes and nonnegative time. They do not yet
identify a differential/distributional generator, a kernel, or a PDE solution.
No equality with the original paper's Sobolev norms is asserted here.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped NNReal Topology

namespace KS

/-- Mathlib's concrete Fourier isometry on complex L² with real-line Lebesgue measure. -/
def fourierL2 : L2 ≃ₗᵢ[ℂ] L2 := Lp.fourierTransformₗᵢ ℝ ℂ

/-- The actual bounded complex-linear evolution `F⁻¹ Mη(t) F`. -/
def evolution (η : ℝ) (t : ℝ≥0) : L2 →L[ℂ] L2 :=
  fourierL2.symm.toLinearIsometry.toContinuousLinearMap ∘L
    multiplication η t ∘L fourierL2.toLinearIsometry.toContinuousLinearMap

theorem evolution_apply (η : ℝ) (t : ℝ≥0) (f : L2) :
    evolution η t f = fourierL2.symm (multiplication η t (fourierL2 f)) := rfl

theorem evolution_zero_apply (η : ℝ) (f : L2) : evolution η 0 f = f := by
  simp only [evolution_apply, multiplication_zero_apply, LinearIsometryEquiv.symm_apply_apply]

theorem evolution_zero (η : ℝ) : evolution η 0 = ContinuousLinearMap.id ℂ L2 :=
  ContinuousLinearMap.ext (evolution_zero_apply η)

theorem evolution_add_apply (η : ℝ) (s t : ℝ≥0) (f : L2) :
    evolution η (s + t) f = evolution η s (evolution η t f) := by
  simp only [evolution_apply, multiplication_add_apply, LinearIsometryEquiv.apply_symm_apply]

theorem evolution_add (η : ℝ) (s t : ℝ≥0) :
    evolution η (s + t) = evolution η s ∘L evolution η t :=
  ContinuousLinearMap.ext (evolution_add_apply η s t)

/-- The upper bound uses the exact scalar spectral threshold `1/4`. -/
theorem norm_evolution_apply_le (η : ℝ) (t : ℝ≥0) (f : L2) :
    ‖evolution η t f‖ ≤ Real.exp ((1 / 4 - η) * (t : ℝ)) * ‖f‖ := by
  simpa only [evolution_apply, LinearIsometryEquiv.norm_map] using
    norm_multiplication_apply_le η t (fourierL2 f)

theorem norm_evolution_le (η : ℝ) (t : ℝ≥0) :
    ‖evolution η t‖ ≤ Real.exp ((1 / 4 - η) * (t : ℝ)) :=
  (evolution η t).opNorm_le_bound (Real.exp_nonneg _) (norm_evolution_apply_le η t)

theorem norm_evolution_le_one {η : ℝ} (hη : 1 / 4 ≤ η) (t : ℝ≥0) :
    ‖evolution η t‖ ≤ 1 :=
  (norm_evolution_le η t).trans (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hη) t.property))

theorem norm_evolution_apply_le_self {η : ℝ} (hη : 1 / 4 ≤ η)
    (t : ℝ≥0) (f : L2) : ‖evolution η t f‖ ≤ ‖f‖ :=
  ((evolution η t).le_opNorm f).trans
    ((mul_le_mul_of_nonneg_right (norm_evolution_le_one hη t) (norm_nonneg f)).trans_eq
      (one_mul _))

/-- Strong continuity follows from the proved L² multiplier continuity. -/
theorem continuous_evolution (η : ℝ) (f : L2) :
    Continuous (fun t : ℝ≥0 => evolution η t f) :=
  fourierL2.symm.continuous.comp (continuous_multiplication η (fourierL2 f))

/-- In the nonnegative time domain this is continuity from the right at zero. -/
theorem tendsto_evolution_zero (η : ℝ) (f : L2) :
    Tendsto (fun t : ℝ≥0 => evolution η t f) (𝓝 0) (𝓝 f) := by
  simpa only [evolution_zero_apply] using (continuous_evolution η f).tendsto 0

/-- The unweighted case is included without an additional assumption on `η`. -/
theorem norm_evolution_unweighted_le (t : ℝ≥0) (f : L2) :
    ‖evolution 0 t f‖ ≤ Real.exp ((1 / 4 : ℝ) * (t : ℝ)) * ‖f‖ := by
  simpa only [sub_zero] using norm_evolution_apply_le 0 t f

end KS
