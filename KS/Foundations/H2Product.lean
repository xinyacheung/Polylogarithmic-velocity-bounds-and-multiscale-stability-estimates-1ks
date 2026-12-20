module

public import KS.Foundations.H2SchwartzCore
public import KS.Regularity.MildH2Regularity

/-! # Continuous bilinear H² multiplication and continuous trajectory squares -/

@[expose] public section
noncomputable section
open MeasureTheory Filter SchwartzMap LineDeriv
open scoped ENNReal NNReal

namespace KS

def h2Mul : H2 →L[ℂ] H2 →L[ℂ] H2 :=
  let inverseCoordinate :=
    (BesselPotentialSpace.toLpₗᵢ ℝ ℂ 2 2).symm.toLinearIsometry.toContinuousLinearMap
  (ContinuousLinearMap.compL ℂ H2 L2 H2 inverseCoordinate).comp
    (h2Product0 - ((physicalFrequencyScale ^ 2)⁻¹ : ℝ) • h2Product2)

theorem h2Mul_toLp (U V : H2) :
    (h2Mul U V).toLp = h2Product0 U V - ((physicalFrequencyScale ^ 2)⁻¹ : ℝ) • h2Product2 U V := by
  rw [← BesselPotentialSpace.toLpₗᵢ_apply]
  simp only [h2Mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.apply_symm_apply, sub_apply, smul_apply]

theorem h2Mul_eq_liftH2 (U V : H2) :
    h2Mul U V = liftH2 (h2Product0 U V) (h2Product2 U V)
      (h2Product_distribution_secondDerivative U V) :=
  BesselPotentialSpace.injective_toLp ℝ ℂ 2 2 (by rw [h2Mul_toLp, liftH2_toLp])

theorem h2ToL2_h2Mul (U V : H2) : h2ToL2 (h2Mul U V) = h2Product0 U V := by
  rw [h2Mul_eq_liftH2, h2ToL2_liftH2]

theorem h2D1_h2Mul (U V : H2) : h2D1 (h2Mul U V) = h2Product1 U V :=
  l2_toDistribution_injective (by
    change (h2D1 (h2Mul U V) : 𝓢'(ℝ, ℂ)) = (h2Product1 U V : 𝓢'(ℝ, ℂ))
    rw [h2D1_toDistribution, h2ToL2_h2Mul, h2Product_distribution_derivative])

theorem h2D2_h2Mul (U V : H2) : h2D2 (h2Mul U V) = h2Product2 U V := by
  rw [h2Mul_eq_liftH2, h2D2_liftH2]

theorem coeFn_h2ToL2_h2Mul (U V : H2) :
    h2ToL2 (h2Mul U V) =ᵐ[volume] fun x => h2ToL2 U x * h2ToL2 V x := by
  rw [h2ToL2_h2Mul]
  exact coeFn_h2Product0 U V

theorem coeFn_h2ToL2_h2Mul_eq_productL1 (U V : H2) :
    (h2ToL2 (h2Mul U V) : ℝ → ℂ) =ᵐ[volume] productL1 (h2ToL2 U) (h2ToL2 V) := by
  rw [h2ToL2_h2Mul]
  exact coeFn_h2Product0_eq_productL1 U V

def h2MulConstant : ℝ :=
  h2RepresentativeConstant0 + (physicalFrequencyScale ^ 2)⁻¹ *
    (2 * physicalFrequencyScale ^ 2 * h2RepresentativeConstant0 +
      2 * physicalFrequencyScale * h2RepresentativeConstant1)

theorem norm_h2Mul_le (U V : H2) :
    ‖h2Mul U V‖ ≤ h2MulConstant * ‖U‖ * ‖V‖ := by
  rw [← BesselPotentialSpace.norm_toLp_eq, h2Mul_toLp]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg physicalFrequencyScale))]
  simpa only [h2MulConstant, add_mul, mul_assoc] using
    add_le_add (norm_h2Product0_le U V)
      (mul_le_mul_of_nonneg_left (norm_h2Product2_le U V)
        (inv_nonneg.mpr (sq_nonneg physicalFrequencyScale)))

theorem continuous_h2Square : Continuous (fun U : H2 => h2Mul U U) :=
  h2Mul.continuous.clm_apply continuous_id

def h2TrajectorySquare {T : ℝ≥0} (U : H2Trajectory T) : H2Trajectory T :=
  ⟨fun t => h2Mul (U t) (U t), continuous_h2Square.comp U.continuous⟩

theorem h2TrajectorySquare_apply {T : ℝ≥0} (U : H2Trajectory T) (t : TimeInterval T) :
    h2TrajectorySquare U t = h2Mul (U t) (U t) := rfl

theorem coeFn_h2ToL2_h2TrajectorySquare {T : ℝ≥0} (U : H2Trajectory T) (t : TimeInterval T) :
    (h2ToL2 (h2TrajectorySquare U t) : ℝ → ℂ) =ᵐ[volume]
      productL1 (h2ToL2 (U t)) (h2ToL2 (U t)) :=
  coeFn_h2ToL2_h2Mul_eq_productL1 (U t) (U t)

theorem coeFn_h2ToL2_mildH2TrajectorySquare (η : ℝ) (T : ℝ≥0) (U₀ : H2) (u : Trajectory T)
    (hu : IsWeightedMildSolution η T (h2ToL2 U₀) u) (t : TimeInterval T) :
    (h2ToL2 (h2TrajectorySquare (mildH2Trajectory η T U₀ u) t) : ℝ → ℂ) =ᵐ[volume]
      productL1 (u t) (u t) := by
  simpa only [h2ToL2_mildH2Trajectory η T U₀ u hu t] using
    coeFn_h2ToL2_h2TrajectorySquare (mildH2Trajectory η T U₀ u) t

end KS
