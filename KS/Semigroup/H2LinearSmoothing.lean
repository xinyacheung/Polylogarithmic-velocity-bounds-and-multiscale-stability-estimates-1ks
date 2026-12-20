module

public import KS.Semigroup.H2Evolution
public import KS.Semigroup.HigherSmoothingBounds
public import KS.Foundations.Trajectory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Positive-time H² smoothing of the actual evolution on all of L² -/

@[expose] public section
noncomputable section
open MeasureTheory Filter SchwartzMap LineDeriv
open scoped NNReal ENNReal

namespace KS

theorem secondHalfMultiplier_double (η : ℝ) (t : ℝ≥0) (ω : ℝ) :
    secondHalfMultiplier η (t + t) ω = secondFrequencyMultiplier η t ω := by
  simp only [secondHalfMultiplier, secondFrequencyMultiplier, mul_pow, Complex.I_sq,
    mul_neg_one, ← Complex.ofReal_pow, add_self_div_two]

theorem norm_secondHalfMultiplier_double_le (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (ω : ℝ) :
    ‖secondHalfMultiplier η (t + t) ω‖ ≤
      2 * Real.exp ((1 / 2 - η) * (t : ℝ)) * (t : ℝ) ^ (-(1 / 2 : ℝ)) :=
  (norm_secondHalfMultiplier_le η (t + t) (add_pos ht ht) ω).trans (by
    rw [NNReal.coe_add, add_self_div_two]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ht (le_add_of_nonneg_right t.property) (by norm_num))
      (mul_nonneg (by norm_num) (Real.exp_nonneg _)))

theorem norm_derivativeFrequencyMultiplier_le_evolution (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (ω : ℝ) :
    ‖derivativeFrequencyMultiplier η t ω‖ ≤ Real.exp ((1 / 4 - η) * (t : ℝ)) +
      2 * Real.exp ((1 / 2 - η) * (t : ℝ)) * (t : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have habs : |physicalFrequencyScale * ω| ≤ 1 + (physicalFrequencyScale * ω) ^ 2 := by
    nlinarith only [sq_abs (physicalFrequencyScale * ω), abs_nonneg (physicalFrequencyScale * ω),
      sq_nonneg (|physicalFrequencyScale * ω| - 1)]
  calc
    ‖derivativeFrequencyMultiplier η t ω‖ =
        |physicalFrequencyScale * ω| * ‖frequencyMultiplier η t ω‖ := by
      simp only [derivativeFrequencyMultiplier, physicalFrequencyScale, norm_mul,
        Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_mul]
    _ ≤ (1 + (physicalFrequencyScale * ω) ^ 2) * ‖frequencyMultiplier η t ω‖ :=
      mul_le_mul_of_nonneg_right habs (norm_nonneg _)
    _ = ‖frequencyMultiplier η t ω‖ + ‖secondHalfMultiplier η (t + t) ω‖ := by
      simp only [norm_secondHalfMultiplier, add_self_div_two, add_mul, one_mul]
    _ ≤ _ := add_le_add (norm_frequencyMultiplier_le η t ω)
      (norm_secondHalfMultiplier_double_le η t ht ω)

theorem derivativeFrequencyMultiplier_memLp_top (η : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    MemLp (derivativeFrequencyMultiplier η t) ∞ volume :=
  memLp_top_of_bound (continuous_derivativeFrequencyMultiplier η t).aestronglyMeasurable _
    (Eventually.of_forall (norm_derivativeFrequencyMultiplier_le_evolution η t ht))

def evolutionD1 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) : L2 →L[ℂ] L2 :=
  boundedFourierMultiplier (derivativeFrequencyMultiplier η t)
    (derivativeFrequencyMultiplier_memLp_top η t ht)

def evolutionD2 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) : L2 →L[ℂ] L2 :=
  boundedFourierMultiplier (secondHalfMultiplier η (t + t))
    (secondHalfMultiplier_memLp_top η (t + t) (add_pos ht ht))

theorem coeFn_fourierL2_evolutionD1 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L2) :
    fourierL2 (evolutionD1 η t ht f) =ᵐ[volume] fun ω =>
      derivativeFrequencyMultiplier η t ω * fourierL2 f ω :=
  coeFn_fourierL2_boundedFourierMultiplier _ _ f

theorem coeFn_fourierL2_evolutionD2 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L2) :
    fourierL2 (evolutionD2 η t ht f) =ᵐ[volume] fun ω =>
      secondFrequencyMultiplier η t ω * fourierL2 f ω := by
  simpa only [evolutionD2, secondHalfMultiplier_double] using
    (coeFn_fourierL2_boundedFourierMultiplier (secondHalfMultiplier η (t + t))
      (secondHalfMultiplier_memLp_top η (t + t) (add_pos ht ht)) f)

theorem norm_evolutionD2_apply_le (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L2) :
    ‖evolutionD2 η t ht f‖ ≤
      2 * Real.exp ((1 / 2 - η) * (t : ℝ)) * (t : ℝ) ^ (-(1 / 2 : ℝ)) * ‖f‖ :=
  norm_boundedFourierMultiplier_apply_le _ _ _ (norm_secondHalfMultiplier_double_le η t ht) f

theorem distribution_derivative_evolution (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L2) :
    ∂_{(1 : ℝ)} (evolution η t f : 𝓢'(ℝ, ℂ)) = (evolutionD1 η t ht f : 𝓢'(ℝ, ℂ)) := by
  simpa only [LinearIsometryEquiv.symm_apply_apply] using
    (distribution_derivative_fourierL2_symm (fourierL2 (evolution η t f))
      (fourierL2 (evolutionD1 η t ht f)) (by
        filter_upwards [coeFn_fourierL2_evolution η t f, coeFn_fourierL2_evolutionD1 η t ht f]
          with ω hm hd
        simp only [hd, hm, derivativeFrequencyMultiplier, Complex.ofReal_mul, Complex.ofReal_ofNat,
          mul_assoc, mul_left_comm, mul_comm]))

theorem distribution_derivative_evolutionD1 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L2) :
    ∂_{(1 : ℝ)} (evolutionD1 η t ht f : 𝓢'(ℝ, ℂ)) = (evolutionD2 η t ht f : 𝓢'(ℝ, ℂ)) := by
  simpa only [LinearIsometryEquiv.symm_apply_apply] using
    (distribution_derivative_fourierL2_symm (fourierL2 (evolutionD1 η t ht f))
      (fourierL2 (evolutionD2 η t ht f)) (by
        filter_upwards [coeFn_fourierL2_evolutionD1 η t ht f, coeFn_fourierL2_evolutionD2 η t ht f]
          with ω h₁ h₂
        simp only [h₁, h₂, secondFrequencyMultiplier_eq_derivative, mul_assoc]))

theorem distribution_secondDerivative_evolution (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L2) :
    ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (evolution η t f : 𝓢'(ℝ, ℂ))) =
      (evolutionD2 η t ht f : 𝓢'(ℝ, ℂ)) := by
  rw [distribution_derivative_evolution η t ht, distribution_derivative_evolutionD1]

def evolutionL2ToH2 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) : L2 →L[ℂ] H2 :=
  (BesselPotentialSpace.toLpₗᵢ ℝ ℂ 2 2).symm.toLinearIsometry.toContinuousLinearMap ∘L
    (evolution η t - (physicalFrequencyScale ^ 2)⁻¹ • evolutionD2 η t ht)

theorem evolutionL2ToH2_toLp (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L2) :
    (evolutionL2ToH2 η t ht f).toLp =
      evolution η t f - (physicalFrequencyScale ^ 2)⁻¹ • evolutionD2 η t ht f := by
  rw [← BesselPotentialSpace.toLpₗᵢ_apply, evolutionL2ToH2, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.apply_symm_apply, sub_apply, smul_apply]

theorem evolutionL2ToH2_eq_lift (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L2) :
    evolutionL2ToH2 η t ht f = liftH2 (evolution η t f) (evolutionD2 η t ht f)
      (distribution_secondDerivative_evolution η t ht f) :=
  BesselPotentialSpace.injective_toLp ℝ ℂ 2 2 (by
    rw [evolutionL2ToH2_toLp, liftH2_toLp])

theorem h2ToL2_evolutionL2ToH2 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L2) :
    h2ToL2 (evolutionL2ToH2 η t ht f) = evolution η t f := by
  rw [evolutionL2ToH2_eq_lift, h2ToL2_liftH2]

theorem h2D2_evolutionL2ToH2 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L2) :
    h2D2 (evolutionL2ToH2 η t ht f) = evolutionD2 η t ht f := by
  rw [evolutionL2ToH2_eq_lift, h2D2_liftH2]

theorem h2N2_evolutionL2ToH2 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L2) :
    h2N2 (evolutionL2ToH2 η t ht f) = ‖evolution η t f - evolutionD2 η t ht f‖ := by
  rw [evolutionL2ToH2_eq_lift, h2N2_liftH2]

theorem h2N2_evolutionL2ToH2_le (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L2) :
    h2N2 (evolutionL2ToH2 η t ht f) ≤ (Real.exp ((1 / 4 - η) * (t : ℝ)) +
      2 * Real.exp ((1 / 2 - η) * (t : ℝ)) * (t : ℝ) ^ (-(1 / 2 : ℝ))) * ‖f‖ := by
  rw [h2N2_evolutionL2ToH2, add_mul]
  exact (norm_sub_le _ _).trans
    (add_le_add (norm_evolution_apply_le η t f) (norm_evolutionD2_apply_le η t ht f))

def includeTimeIntervalFrom (δ T : ℝ≥0) : C(Set.Icc (δ : ℝ) (T : ℝ), TimeInterval T) :=
  ⟨fun t => ⟨t.val, δ.property.trans (Set.mem_Icc.mp t.property).1, (Set.mem_Icc.mp t.property).2⟩,
    continuous_subtype_val.subtype_mk _⟩

def linearH2TrajectoryFrom (η : ℝ) (δ T : ℝ≥0) (hδ : 0 < δ) (f : L2) :
    C(Set.Icc (δ : ℝ) (T : ℝ), H2) :=
  ⟨fun t => evolutionH2 η ⟨t.val - (δ : ℝ), sub_nonneg.mpr (Set.mem_Icc.mp t.property).1⟩
      (evolutionL2ToH2 η δ hδ f),
    (continuous_evolutionH2 η (evolutionL2ToH2 η δ hδ f)).comp
      ((continuous_subtype_val.sub continuous_const).subtype_mk _)⟩

theorem linearH2TrajectoryFrom_apply (η : ℝ) (δ T : ℝ≥0) (hδ : 0 < δ) (f : L2)
    (t : Set.Icc (δ : ℝ) (T : ℝ)) :
    linearH2TrajectoryFrom η δ T hδ f t =
      evolutionH2 η ⟨t.val - (δ : ℝ), sub_nonneg.mpr (Set.mem_Icc.mp t.property).1⟩
        (evolutionL2ToH2 η δ hδ f) := rfl

theorem h2ToL2_linearH2TrajectoryFrom (η : ℝ) (δ T : ℝ≥0) (hδ : 0 < δ) (f : L2)
    (t : Set.Icc (δ : ℝ) (T : ℝ)) :
    h2ToL2 (linearH2TrajectoryFrom η δ T hδ f t) =
      evolution η (timeNNReal (includeTimeIntervalFrom δ T t)) f := by
  let lag : ℝ≥0 := ⟨t.val - (δ : ℝ), sub_nonneg.mpr (Set.mem_Icc.mp t.property).1⟩
  have hsplit : lag + δ = timeNNReal (includeTimeIntervalFrom δ T t) :=
    Subtype.ext (sub_add_cancel (t : ℝ) (δ : ℝ))
  calc
    h2ToL2 (linearH2TrajectoryFrom η δ T hδ f t) =
        h2ToL2 (evolutionH2 η lag (evolutionL2ToH2 η δ hδ f)) :=
      congrArg h2ToL2 (linearH2TrajectoryFrom_apply η δ T hδ f t)
    _ = evolution η lag (h2ToL2 (evolutionL2ToH2 η δ hδ f)) :=
      h2ToL2_evolutionH2 η lag (evolutionL2ToH2 η δ hδ f)
    _ = evolution η lag (evolution η δ f) :=
      congrArg (evolution η lag) (h2ToL2_evolutionL2ToH2 η δ hδ f)
    _ = evolution η (lag + δ) f := (evolution_add_apply η lag δ f).symm
    _ = _ := congrArg (fun s => evolution η s f) hsplit

theorem linearH2TrajectoryFrom_eq_evolutionL2ToH2 (η : ℝ) (δ T : ℝ≥0)
    (hδ : 0 < δ) (f : L2) (t : Set.Icc (δ : ℝ) (T : ℝ)) :
    linearH2TrajectoryFrom η δ T hδ f t =
      evolutionL2ToH2 η (timeNNReal (includeTimeIntervalFrom δ T t))
        (lt_of_lt_of_le hδ (Set.mem_Icc.mp t.property).1) f :=
  h2ToL2_injective (by rw [h2ToL2_linearH2TrajectoryFrom, h2ToL2_evolutionL2ToH2])

end KS
