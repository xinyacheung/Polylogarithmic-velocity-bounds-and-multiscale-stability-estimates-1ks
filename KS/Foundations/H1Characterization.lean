module

public import KS.Foundations.H1Embedding
public import KS.Foundations.H2Characterization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A continuous lift of the physical first derivative graph into Bessel H¹ -/

@[expose] public section
noncomputable section
open MeasureTheory SchwartzMap LineDeriv
open scoped ENNReal

namespace KS

def h1GraphCoordinate : (L2 × L2) →L[ℂ] L2 :=
  (boundedFourierMultiplier h1Rho h1Rho_memLp_top ∘L ContinuousLinearMap.fst ℂ L2 L2) -
    (((physicalFrequencyScale ^ 2)⁻¹ : ℝ) : ℂ) •
      (boundedFourierMultiplier h1Q1 h1Q1_memLp_top ∘L ContinuousLinearMap.snd ℂ L2 L2)

def h1GraphLift : (L2 × L2) →L[ℂ] H1 :=
  (BesselPotentialSpace.toLpₗᵢ ℝ ℂ 1 2).symm.toLinearIsometry.toContinuousLinearMap ∘L
    h1GraphCoordinate

theorem h1GraphLift_toLp (a b : L2) :
    (h1GraphLift (a, b)).toLp = boundedFourierMultiplier h1Rho h1Rho_memLp_top a -
      (physicalFrequencyScale ^ 2)⁻¹ • boundedFourierMultiplier h1Q1 h1Q1_memLp_top b := by
  simp only [h1GraphLift, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  rw [← BesselPotentialSpace.toLpₗᵢ_apply, LinearIsometryEquiv.apply_symm_apply]
  simp only [h1GraphCoordinate, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Complex.coe_smul]
  rfl

theorem besselPotential_neg_one_deriv_l2 (b : L2) :
    TemperedDistribution.besselPotential ℝ ℂ (-1) (∂_{(1 : ℝ)} (b : 𝓢'(ℝ, ℂ))) =
      (boundedFourierMultiplier h1Q1 h1Q1_memLp_top b : 𝓢'(ℝ, ℂ)) := by
  let g : ℝ → ℂ := fun ω => (ω : ℂ) * h1Rho ω
  have hg : g.HasTemperateGrowth := Complex.hasTemperateGrowth_ofReal.mul hasTemperateGrowth_h1Rho
  have hfun : (fun ω : ℝ => Complex.ofReal
      (inner ℝ ω (1 : ℝ) * (1 + ‖ω‖ ^ 2) ^ (-1 / 2 : ℝ))) = g := by
    funext ω
    simp only [g, Real.inner_apply, mul_one, Real.norm_eq_abs, sq_abs, Complex.ofReal_mul, h1Rho, neg_div]
  have hsymbol : h1Q1 = (2 * (Real.pi : ℂ) * Complex.I) • g := by
    funext ω
    simp only [Pi.smul_apply, smul_eq_mul, g, h1Q1_eq_physicalDerivative, mul_assoc]
  rw [TemperedDistribution.besselPotential_neg_one_lineDerivOp_eq, hfun,
    ← smul_apply, ← TemperedDistribution.fourierMultiplierCLM_smul hg, ← hsymbol,
    boundedFourierMultiplier_toDistribution h1Q1 h1Q1_memLp_top hasTemperateGrowth_h1Q1]

theorem besselPotential_one_eq_h1GraphLift_toLp (a b : L2)
    (h : ∂_{(1 : ℝ)} (a : 𝓢'(ℝ, ℂ)) = (b : 𝓢'(ℝ, ℂ))) :
    TemperedDistribution.besselPotential ℝ ℂ 1 (a : 𝓢'(ℝ, ℂ)) =
      ((h1GraphLift (a, b)).toLp : 𝓢'(ℝ, ℂ)) := by
  calc
    TemperedDistribution.besselPotential ℝ ℂ 1 (a : 𝓢'(ℝ, ℂ)) =
        TemperedDistribution.besselPotential ℝ ℂ (-1)
          (TemperedDistribution.besselPotential ℝ ℂ 2 (a : 𝓢'(ℝ, ℂ))) := by
      rw [TemperedDistribution.besselPotential_besselPotential_apply]
      norm_num
    _ = TemperedDistribution.besselPotential ℝ ℂ (-1) (a : 𝓢'(ℝ, ℂ)) -
        (physicalFrequencyScale ^ 2)⁻¹ •
          TemperedDistribution.besselPotential ℝ ℂ (-1) (∂_{(1 : ℝ)} (b : 𝓢'(ℝ, ℂ))) := by
      rw [besselPotential_two_eq, h, map_sub, ContinuousLinearMap.map_smul_of_tower]
    _ = ((h1GraphLift (a, b)).toLp : 𝓢'(ℝ, ℂ)) := by
      rw [besselPotential_neg_one_deriv_l2, besselPotential_neg_one_eq,
        ← boundedFourierMultiplier_toDistribution h1Rho h1Rho_memLp_top hasTemperateGrowth_h1Rho,
        h1GraphLift_toLp]
      simp only [← Lp.toTemperedDistributionCLM_apply, map_sub, ContinuousLinearMap.map_smul_of_tower]

theorem h1GraphLift_toDistr (a b : L2)
    (h : ∂_{(1 : ℝ)} (a : 𝓢'(ℝ, ℂ)) = (b : 𝓢'(ℝ, ℂ))) :
    (h1GraphLift (a, b)).toDistr = (a : 𝓢'(ℝ, ℂ)) :=
  (BesselPotentialSpace.besselPotential_neg_toLp_eq (f := h1GraphLift (a, b))).symm.trans
    ((TemperedDistribution.besselPotential_neg_apply_eq_iff (1 : ℝ) _ _).mpr
      (besselPotential_one_eq_h1GraphLift_toLp a b h))

theorem h1ToL2_h1GraphLift (a b : L2)
    (h : ∂_{(1 : ℝ)} (a : 𝓢'(ℝ, ℂ)) = (b : 𝓢'(ℝ, ℂ))) :
    h1ToL2 (h1GraphLift (a, b)) = a :=
  l2_toDistribution_injective
    ((h1ToL2_toDistribution (h1GraphLift (a, b))).trans (h1GraphLift_toDistr a b h))

theorem h1D1_h1GraphLift (a b : L2)
    (h : ∂_{(1 : ℝ)} (a : 𝓢'(ℝ, ℂ)) = (b : 𝓢'(ℝ, ℂ))) :
    h1D1 (h1GraphLift (a, b)) = b := by
  apply l2_toDistribution_injective
  simpa only [h1D1_toDistribution, h1ToL2_h1GraphLift a b h] using h

theorem h1_firstDerivative_graph_iff (a b : L2) :
    (∃ U : H1, h1ToL2 U = a ∧ h1D1 U = b) ↔
      ∂_{(1 : ℝ)} (a : 𝓢'(ℝ, ℂ)) = (b : 𝓢'(ℝ, ℂ)) := by
  constructor
  · rintro ⟨U, rfl, rfl⟩
    exact (h1D1_toDistribution U).symm
  · exact fun h => ⟨h1GraphLift (a, b), h1ToL2_h1GraphLift a b h, h1D1_h1GraphLift a b h⟩

theorem existsUnique_h1_firstDerivative_graph (a b : L2)
    (h : ∂_{(1 : ℝ)} (a : 𝓢'(ℝ, ℂ)) = (b : 𝓢'(ℝ, ℂ))) :
    ∃! U : H1, h1ToL2 U = a ∧ h1D1 U = b := by
  refine ⟨h1GraphLift (a, b), ⟨h1ToL2_h1GraphLift a b h, h1D1_h1GraphLift a b h⟩, ?_⟩
  intro U hU
  exact h1ToL2_injective (hU.1.trans (h1ToL2_h1GraphLift a b h).symm)

theorem exists_h1ToL2_iff (a : L2) :
    (∃ U : H1, h1ToL2 U = a) ↔ ∃ b : L2, ∂_{(1 : ℝ)} (a : 𝓢'(ℝ, ℂ)) = (b : 𝓢'(ℝ, ℂ)) :=
  ⟨fun ⟨U, ha⟩ => ⟨h1D1 U, (h1_firstDerivative_graph_iff a (h1D1 U)).mp ⟨U, ha, rfl⟩⟩,
    fun ⟨b, h⟩ => ⟨h1GraphLift (a, b), h1ToL2_h1GraphLift a b h⟩⟩

theorem h1GraphLift_h1ToL2_h1D1 (U : H1) :
    h1GraphLift (h1ToL2 U, h1D1 U) = U :=
  h1ToL2_injective (h1ToL2_h1GraphLift _ _ (h1D1_toDistribution U).symm)

theorem h1_toLp_eq (U : H1) :
    U.toLp = boundedFourierMultiplier h1Rho h1Rho_memLp_top (h1ToL2 U) -
      (physicalFrequencyScale ^ 2)⁻¹ • boundedFourierMultiplier h1Q1 h1Q1_memLp_top (h1D1 U) := by
  simpa only [h1GraphLift_h1ToL2_h1D1] using h1GraphLift_toLp (h1ToL2 U) (h1D1 U)

theorem norm_h1GraphLift_le (a b : L2) :
    ‖h1GraphLift (a, b)‖ ≤ ‖a‖ + physicalFrequencyScale⁻¹ * ‖b‖ := by
  rw [← BesselPotentialSpace.norm_toLp_eq, h1GraphLift_toLp]
  have hρ : ‖boundedFourierMultiplier h1Rho h1Rho_memLp_top a‖ ≤ ‖a‖ := by
    simpa only [one_mul] using
      norm_boundedFourierMultiplier_apply_le h1Rho h1Rho_memLp_top 1 norm_h1Rho_le a
  have hq := norm_boundedFourierMultiplier_apply_le h1Q1 h1Q1_memLp_top _ norm_h1Q1_le b
  have hcoef : 0 ≤ (physicalFrequencyScale ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  have hcancel : (physicalFrequencyScale ^ 2)⁻¹ * physicalFrequencyScale = physicalFrequencyScale⁻¹ := by
    field_simp [physicalFrequencyScale_pos.ne']
  calc
    _ ≤ ‖boundedFourierMultiplier h1Rho h1Rho_memLp_top a‖ +
        ‖(physicalFrequencyScale ^ 2)⁻¹ • boundedFourierMultiplier h1Q1 h1Q1_memLp_top b‖ := norm_sub_le _ _
    _ ≤ ‖a‖ + (physicalFrequencyScale ^ 2)⁻¹ * (physicalFrequencyScale * ‖b‖) := by
      rw [norm_smul, Real.norm_of_nonneg hcoef]
      exact add_le_add hρ (mul_le_mul_of_nonneg_left hq hcoef)
    _ = _ := by rw [← mul_assoc, hcancel]

theorem norm_le_h1_graphNorm (U : H1) :
    ‖U‖ ≤ ‖h1ToL2 U‖ + physicalFrequencyScale⁻¹ * ‖h1D1 U‖ := by
  simpa only [h1GraphLift_h1ToL2_h1D1] using norm_h1GraphLift_le (h1ToL2 U) (h1D1 U)

theorem h1_graphNorm_le (U : H1) :
    ‖h1ToL2 U‖ + physicalFrequencyScale⁻¹ * ‖h1D1 U‖ ≤ 2 * ‖U‖ := by
  calc
    _ ≤ ‖U‖ + physicalFrequencyScale⁻¹ * (physicalFrequencyScale * ‖U‖) :=
      add_le_add (norm_h1ToL2_le U)
        (mul_le_mul_of_nonneg_left (norm_h1D1_le U) (inv_nonneg.mpr physicalFrequencyScale_pos.le))
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ physicalFrequencyScale_pos.ne', one_mul, two_mul]

theorem continuous_h1_iff {X : Type*} [TopologicalSpace X] (F : X → H1) :
    Continuous F ↔ Continuous (fun x => h1ToL2 (F x)) ∧ Continuous (fun x => h1D1 (F x)) := by
  constructor
  · intro hF
    exact ⟨h1ToL2.continuous.comp hF, h1D1.continuous.comp hF⟩
  · rintro ⟨h₀, h₁⟩
    have h := h1GraphLift.continuous.comp (h₀.prodMk h₁)
    change Continuous (fun x => h1GraphLift (h1ToL2 (F x), h1D1 (F x))) at h
    simpa only [h1GraphLift_h1ToL2_h1D1] using h

def h1LiftContinuousMap {X : Type*} [TopologicalSpace X] (a b : C(X, L2)) : C(X, H1) :=
  ⟨fun x => h1GraphLift (a x, b x), h1GraphLift.continuous.comp (a.continuous.prodMk b.continuous)⟩

theorem h1LiftContinuousMap_apply {X : Type*} [TopologicalSpace X] (a b : C(X, L2)) (x : X) :
    h1LiftContinuousMap a b x = h1GraphLift (a x, b x) := rfl

theorem h1ToL2_h1LiftContinuousMap {X : Type*} [TopologicalSpace X] (a b : C(X, L2))
    (h : ∀ x, ∂_{(1 : ℝ)} (a x : 𝓢'(ℝ, ℂ)) = (b x : 𝓢'(ℝ, ℂ))) (x : X) :
    h1ToL2 (h1LiftContinuousMap a b x) = a x :=
  h1ToL2_h1GraphLift (a x) (b x) (h x)

theorem h1D1_h1LiftContinuousMap {X : Type*} [TopologicalSpace X] (a b : C(X, L2))
    (h : ∀ x, ∂_{(1 : ℝ)} (a x : 𝓢'(ℝ, ℂ)) = (b x : 𝓢'(ℝ, ℂ))) (x : X) :
    h1D1 (h1LiftContinuousMap a b x) = b x :=
  h1D1_h1GraphLift (a x) (b x) (h x)

end KS
