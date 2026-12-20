module

public import KS.Semigroup.L2DerivativeContinuity
import Mathlib.Tactic.Positivity

/-! # The actual first derivative evolution as a map into H² -/

@[expose] public section
noncomputable section
open MeasureTheory SchwartzMap LineDeriv
open scoped NNReal

namespace KS

def evolutionD1ToH2 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) : L2 →L[ℂ] H2 :=
  (BesselPotentialSpace.toLpₗᵢ ℝ ℂ 2 2).symm.toLinearIsometry.toContinuousLinearMap ∘L
    (evolutionD1 η t ht - (physicalFrequencyScale ^ 2)⁻¹ • evolutionD3 η t ht)

theorem evolutionD1ToH2_apply (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L2) :
    evolutionD1ToH2 η t ht f = (BesselPotentialSpace.toLpₗᵢ ℝ ℂ 2 2).symm
      (evolutionD1 η t ht f - (physicalFrequencyScale ^ 2)⁻¹ • evolutionD3 η t ht f) :=
  rfl

theorem evolutionD1ToH2_toLp (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L2) :
    (evolutionD1ToH2 η t ht f).toLp =
      evolutionD1 η t ht f - (physicalFrequencyScale ^ 2)⁻¹ • evolutionD3 η t ht f := by
  rw [evolutionD1ToH2_apply, ← BesselPotentialSpace.toLpₗᵢ_apply]
  exact (BesselPotentialSpace.toLpₗᵢ ℝ ℂ 2 2).apply_symm_apply _

theorem evolutionD1ToH2_eq_lift (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L2) :
    evolutionD1ToH2 η t ht f = liftH2 (evolutionD1 η t ht f) (evolutionD3 η t ht f)
      (distribution_secondDerivative_evolutionD1 η t ht f) :=
  BesselPotentialSpace.injective_toLp ℝ ℂ 2 2 (by
    rw [evolutionD1ToH2_toLp, liftH2_toLp])

theorem h2ToL2_evolutionD1ToH2 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L2) :
    h2ToL2 (evolutionD1ToH2 η t ht f) = evolutionD1 η t ht f := by
  rw [evolutionD1ToH2_eq_lift, h2ToL2_liftH2]

theorem h2D1_evolutionD1ToH2 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L2) :
    h2D1 (evolutionD1ToH2 η t ht f) = evolutionD2 η t ht f := by
  apply l2_toDistribution_injective
  simpa only [h2D1_toDistribution, h2ToL2_evolutionD1ToH2] using
    distribution_derivative_evolutionD1 η t ht f

theorem h2D2_evolutionD1ToH2 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L2) :
    h2D2 (evolutionD1ToH2 η t ht f) = evolutionD3 η t ht f := by
  rw [evolutionD1ToH2_eq_lift, h2D2_liftH2]

theorem h2N2_evolutionD1ToH2 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L2) :
    h2N2 (evolutionD1ToH2 η t ht f) = ‖evolutionD1 η t ht f - evolutionD3 η t ht f‖ := by
  rw [evolutionD1ToH2_eq_lift, h2N2_liftH2]

theorem h2N2_evolutionD1ToH2_le (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L2) :
    h2N2 (evolutionD1ToH2 η t ht f) ≤ Real.exp ((1 / 2 - η) * (t : ℝ)) *
      (2 * (t : ℝ) ^ (-(1 / 4 : ℝ)) + 8 * (t : ℝ) ^ (-(3 / 4 : ℝ))) * ‖f‖ := by
  rw [h2N2_evolutionD1ToH2]
  have h := (norm_sub_le (evolutionD1 η t ht f) (evolutionD3 η t ht f)).trans
    (add_le_add (norm_evolutionD1_apply_le η t ht f) (norm_evolutionD3_apply_le η t ht f))
  simpa only [mul_add, add_mul, mul_assoc, mul_left_comm, mul_comm] using h

theorem norm_evolutionD1ToH2_apply_le (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L2) :
    ‖evolutionD1ToH2 η t ht f‖ ≤ Real.exp ((1 / 2 - η) * (t : ℝ)) *
      (2 * (t : ℝ) ^ (-(1 / 4 : ℝ)) + 8 * (t : ℝ) ^ (-(3 / 4 : ℝ))) * ‖f‖ :=
  (norm_le_h2N2 _).trans (h2N2_evolutionD1ToH2_le η t ht f)

theorem norm_evolutionD1ToH2_le (η : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    ‖evolutionD1ToH2 η t ht‖ ≤ Real.exp ((1 / 2 - η) * (t : ℝ)) *
      (2 * (t : ℝ) ^ (-(1 / 4 : ℝ)) + 8 * (t : ℝ) ^ (-(3 / 4 : ℝ))) :=
  (evolutionD1ToH2 η t ht).opNorm_le_bound (by positivity) (norm_evolutionD1ToH2_apply_le η t ht)

theorem continuous_evolutionD1ToH2_joint (η : ℝ) :
    Continuous (fun p : PositiveTime × L2 => evolutionD1ToH2 η p.1.val p.1.property p.2) :=
  ((BesselPotentialSpace.toLpₗᵢ ℝ ℂ 2 2).symm.continuous.comp
    ((continuous_evolutionD1_joint η).sub
      ((continuous_evolutionD3_joint η).const_smul ((physicalFrequencyScale ^ 2)⁻¹)))).congr
        (fun p => (evolutionD1ToH2_apply η p.1.val p.1.property p.2).symm)

end KS
