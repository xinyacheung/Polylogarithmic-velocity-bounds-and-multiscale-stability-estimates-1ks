module

public import KS.Foundations.H3Embedding
public import KS.Foundations.H1Characterization
public import KS.Foundations.Trajectory
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The continuous physical L²/H² first-derivative graph lift into Bessel H³ -/

@[expose] public section
noncomputable section
open MeasureTheory SchwartzMap LineDeriv
open scoped NNReal

namespace KS

def h3GraphRemainder : (L2 × H2) →L[ℂ] L2 :=
  ContinuousLinearMap.fst ℂ L2 H2 -
    (((physicalFrequencyScale ^ 2)⁻¹ : ℝ) : ℂ) • (h2D1 ∘L ContinuousLinearMap.snd ℂ L2 H2)

theorem h3GraphRemainder_apply (a : L2) (U : H2) :
    h3GraphRemainder (a, U) = a - (physicalFrequencyScale ^ 2)⁻¹ • h2D1 U := by
  simp only [h3GraphRemainder, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Complex.coe_smul]
  rfl

/-- A continuous linear lift on all pairs. The physical projection identities hold on the graph. -/
def h3GraphLift : (L2 × H2) →L[ℂ] H3 :=
  let coordinate := (BesselPotentialSpace.toLpₗᵢ ℝ ℂ 2 2).toLinearIsometry.toContinuousLinearMap
    ∘L ContinuousLinearMap.snd ℂ L2 H2
  (BesselPotentialSpace.toLpₗᵢ ℝ ℂ 3 2).symm.toLinearIsometry.toContinuousLinearMap ∘L
    h1GraphCoordinate ∘L h3GraphRemainder.prod coordinate

theorem h3GraphLift_toLp (a : L2) (U : H2) :
    (h3GraphLift (a, U)).toLp = (h1GraphLift (h3GraphRemainder (a, U), U.toLp)).toLp := by
  simp only [h3GraphLift, h1GraphLift, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd',
    ← BesselPotentialSpace.toLpₗᵢ_apply, LinearIsometryEquiv.apply_symm_apply]

theorem besselPotential_two_eq_h3GraphRemainder (a : L2) (U : H2)
    (h : ∂_{(1 : ℝ)} (a : 𝓢'(ℝ, ℂ)) = (h2ToL2 U : 𝓢'(ℝ, ℂ))) :
    TemperedDistribution.besselPotential ℝ ℂ 2 (a : 𝓢'(ℝ, ℂ)) =
      (h3GraphRemainder (a, U) : 𝓢'(ℝ, ℂ)) := by
  rw [besselPotential_two_eq, h, ← h2D1_toDistribution, h3GraphRemainder_apply]
  simp only [← Lp.toTemperedDistributionCLM_apply, map_sub, ContinuousLinearMap.map_smul_of_tower]

theorem distribution_derivative_h3GraphRemainder (a : L2) (U : H2)
    (h : ∂_{(1 : ℝ)} (a : 𝓢'(ℝ, ℂ)) = (h2ToL2 U : 𝓢'(ℝ, ℂ))) :
    ∂_{(1 : ℝ)} (h3GraphRemainder (a, U) : 𝓢'(ℝ, ℂ)) = (U.toLp : 𝓢'(ℝ, ℂ)) := by
  let ι : L2 →L[ℂ] 𝓢'(ℝ, ℂ) := Lp.toTemperedDistributionCLM ℂ volume 2
  let D : 𝓢'(ℝ, ℂ) →L[ℂ] 𝓢'(ℝ, ℂ) := lineDerivOpCLM ℂ _ (1 : ℝ)
  rw [h3GraphRemainder_apply, h2_toLp_eq U]
  change D (ι (a - (physicalFrequencyScale ^ 2)⁻¹ • h2D1 U)) =
    ι (h2ToL2 U - (physicalFrequencyScale ^ 2)⁻¹ • h2D2 U)
  simp only [ι.map_sub, ι.map_smul_of_tower, D.map_sub, D.map_smul_of_tower]
  rw [show D (ι a) = ι (h2ToL2 U) from h,
    show D (ι (h2D1 U)) = ι (h2D2 U) from (h2D2_toDistribution_D1 U).symm]

theorem besselPotential_three_eq_h3GraphLift_toLp (a : L2) (U : H2)
    (h : ∂_{(1 : ℝ)} (a : 𝓢'(ℝ, ℂ)) = (h2ToL2 U : 𝓢'(ℝ, ℂ))) :
    TemperedDistribution.besselPotential ℝ ℂ 3 (a : 𝓢'(ℝ, ℂ)) =
      ((h3GraphLift (a, U)).toLp : 𝓢'(ℝ, ℂ)) := by
  calc
    _ = TemperedDistribution.besselPotential ℝ ℂ 1
        (TemperedDistribution.besselPotential ℝ ℂ 2 (a : 𝓢'(ℝ, ℂ))) := by
      rw [TemperedDistribution.besselPotential_besselPotential_apply]
      norm_num
    _ = TemperedDistribution.besselPotential ℝ ℂ 1 (h3GraphRemainder (a, U) : 𝓢'(ℝ, ℂ)) := by
      rw [besselPotential_two_eq_h3GraphRemainder a U h]
    _ = ((h1GraphLift (h3GraphRemainder (a, U), U.toLp)).toLp : 𝓢'(ℝ, ℂ)) :=
      besselPotential_one_eq_h1GraphLift_toLp (h3GraphRemainder (a, U)) U.toLp
        (distribution_derivative_h3GraphRemainder a U h)
    _ = _ := by rw [h3GraphLift_toLp]

theorem h3GraphLift_toDistr (a : L2) (U : H2)
    (h : ∂_{(1 : ℝ)} (a : 𝓢'(ℝ, ℂ)) = (h2ToL2 U : 𝓢'(ℝ, ℂ))) :
    (h3GraphLift (a, U)).toDistr = (a : 𝓢'(ℝ, ℂ)) :=
  (BesselPotentialSpace.besselPotential_neg_toLp_eq (f := h3GraphLift (a, U))).symm.trans
    ((TemperedDistribution.besselPotential_neg_apply_eq_iff (3 : ℝ) _ _).mpr
      (besselPotential_three_eq_h3GraphLift_toLp a U h))

theorem h3ToL2_h3GraphLift (a : L2) (U : H2)
    (h : ∂_{(1 : ℝ)} (a : 𝓢'(ℝ, ℂ)) = (h2ToL2 U : 𝓢'(ℝ, ℂ))) :
    h3ToL2 (h3GraphLift (a, U)) = a :=
  l2_toDistribution_injective ((h3ToL2_toDistribution _).trans (h3GraphLift_toDistr a U h))

theorem h3D1ToH2_h3GraphLift (a : L2) (U : H2)
    (h : ∂_{(1 : ℝ)} (a : 𝓢'(ℝ, ℂ)) = (h2ToL2 U : 𝓢'(ℝ, ℂ))) :
    h3D1ToH2 (h3GraphLift (a, U)) = U := by
  apply h2ToL2_injective
  apply l2_toDistribution_injective
  change (h2ToL2 (h3D1ToH2 (h3GraphLift (a, U))) : 𝓢'(ℝ, ℂ)) = (h2ToL2 U : 𝓢'(ℝ, ℂ))
  rw [← h3D1ToH2_toDistribution, h3ToL2_h3GraphLift a U h]
  exact h

theorem h3_firstDerivative_graph_iff (a : L2) (U : H2) :
    (∃ V : H3, h3ToL2 V = a ∧ h3D1ToH2 V = U) ↔
      ∂_{(1 : ℝ)} (a : 𝓢'(ℝ, ℂ)) = (h2ToL2 U : 𝓢'(ℝ, ℂ)) := by
  constructor
  · rintro ⟨V, rfl, rfl⟩
    exact h3D1ToH2_toDistribution V
  · exact fun h => ⟨h3GraphLift (a, U), h3ToL2_h3GraphLift a U h, h3D1ToH2_h3GraphLift a U h⟩

theorem existsUnique_h3_firstDerivative_graph (a : L2) (U : H2)
    (h : ∂_{(1 : ℝ)} (a : 𝓢'(ℝ, ℂ)) = (h2ToL2 U : 𝓢'(ℝ, ℂ))) :
    ∃! V : H3, h3ToL2 V = a ∧ h3D1ToH2 V = U :=
  ⟨h3GraphLift (a, U), ⟨h3ToL2_h3GraphLift a U h, h3D1ToH2_h3GraphLift a U h⟩,
    fun _ hV => h3ToL2_injective (hV.1.trans (h3ToL2_h3GraphLift a U h).symm)⟩

theorem h3GraphLift_h3ToL2_h3D1ToH2 (V : H3) :
    h3GraphLift (h3ToL2 V, h3D1ToH2 V) = V :=
  h3ToL2_injective (h3ToL2_h3GraphLift _ _ (h3D1ToH2_toDistribution V))

theorem h3ToH1_h3GraphLift (a : L2) (U : H2)
    (h : ∂_{(1 : ℝ)} (a : 𝓢'(ℝ, ℂ)) = (h2ToL2 U : 𝓢'(ℝ, ℂ))) :
    h3ToH1 (h3GraphLift (a, U)) = h1GraphLift (a, h2ToL2 U) :=
  h1ToL2_injective ((h3ToL2_h3GraphLift a U h).trans (h1ToL2_h1GraphLift a (h2ToL2 U) h).symm)

theorem norm_h3GraphLift_le (a : L2) (U : H2) :
    ‖h3GraphLift (a, U)‖ ≤ ‖a‖ + 2 * physicalFrequencyScale⁻¹ * ‖U‖ := by
  have hcoef : 0 ≤ (physicalFrequencyScale ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  have hcancel : (physicalFrequencyScale ^ 2)⁻¹ * physicalFrequencyScale = physicalFrequencyScale⁻¹ := by
    field_simp [physicalFrequencyScale_pos.ne']
  have hz : ‖h3GraphRemainder (a, U)‖ ≤ ‖a‖ + physicalFrequencyScale⁻¹ * ‖U‖ := by
    rw [h3GraphRemainder_apply]
    calc
      _ ≤ ‖a‖ + ‖(physicalFrequencyScale ^ 2)⁻¹ • h2D1 U‖ := norm_sub_le _ _
      _ ≤ ‖a‖ + (physicalFrequencyScale ^ 2)⁻¹ * (physicalFrequencyScale * ‖U‖) := by
        rw [norm_smul, Real.norm_of_nonneg hcoef]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_h2D1_le U) hcoef)
      _ = _ := by rw [← mul_assoc, hcancel]
  calc
    _ = ‖h1GraphLift (h3GraphRemainder (a, U), U.toLp)‖ := by
      rw [← BesselPotentialSpace.norm_toLp_eq (h3GraphLift (a, U)), h3GraphLift_toLp,
        BesselPotentialSpace.norm_toLp_eq]
    _ ≤ ‖h3GraphRemainder (a, U)‖ + physicalFrequencyScale⁻¹ * ‖U‖ := by
      simpa only [BesselPotentialSpace.norm_toLp_eq] using
        norm_h1GraphLift_le (h3GraphRemainder (a, U)) U.toLp
    _ ≤ (‖a‖ + physicalFrequencyScale⁻¹ * ‖U‖) + physicalFrequencyScale⁻¹ * ‖U‖ :=
      add_le_add hz le_rfl
    _ = _ := by ring

theorem norm_h3GraphLift_sub_le (a b : L2) (U V : H2) :
    ‖h3GraphLift (a, U) - h3GraphLift (b, V)‖ ≤ ‖a - b‖ + 2 * physicalFrequencyScale⁻¹ * ‖U - V‖ := by
  calc
    _ = ‖h3GraphLift (a - b, U - V)‖ := congrArg norm (h3GraphLift.map_sub (a, U) (b, V)).symm
    _ ≤ _ := norm_h3GraphLift_le (a - b) (U - V)

theorem norm_le_h3_graphNorm (V : H3) :
    ‖V‖ ≤ ‖h3ToL2 V‖ + 2 * physicalFrequencyScale⁻¹ * ‖h3D1ToH2 V‖ := by
  simpa only [h3GraphLift_h3ToL2_h3D1ToH2] using norm_h3GraphLift_le (h3ToL2 V) (h3D1ToH2 V)

theorem h3_graphNorm_le (V : H3) :
    ‖h3ToL2 V‖ + 2 * physicalFrequencyScale⁻¹ * ‖h3D1ToH2 V‖ ≤ 3 * ‖V‖ := by
  calc
    _ ≤ ‖V‖ + 2 * physicalFrequencyScale⁻¹ * (physicalFrequencyScale * ‖V‖) :=
      add_le_add (norm_h3ToL2_le V)
        (mul_le_mul_of_nonneg_left (norm_h3D1ToH2_le V)
          (mul_nonneg (by norm_num) (inv_nonneg.mpr physicalFrequencyScale_pos.le)))
    _ = _ := by
      rw [mul_assoc (2 : ℝ), ← mul_assoc physicalFrequencyScale⁻¹, inv_mul_cancel₀ physicalFrequencyScale_pos.ne',
        one_mul]
      ring

theorem continuous_h3_iff {X : Type*} [TopologicalSpace X] (F : X → H3) :
    Continuous F ↔ Continuous (fun x => h3ToL2 (F x)) ∧ Continuous (fun x => h3D1ToH2 (F x)) := by
  constructor
  · intro hF
    exact ⟨h3ToL2.continuous.comp hF, h3D1ToH2.continuous.comp hF⟩
  · rintro ⟨ha, hU⟩
    have h := h3GraphLift.continuous.comp (ha.prodMk hU)
    change Continuous (fun x => h3GraphLift (h3ToL2 (F x), h3D1ToH2 (F x))) at h
    simpa only [h3GraphLift_h3ToL2_h3D1ToH2] using h

def h3LiftContinuousMap {X : Type*} [TopologicalSpace X] (a : C(X, L2)) (U : C(X, H2)) : C(X, H3) :=
  ⟨fun x => h3GraphLift (a x, U x), h3GraphLift.continuous.comp (a.continuous.prodMk U.continuous)⟩

theorem h3LiftContinuousMap_apply {X : Type*} [TopologicalSpace X] (a : C(X, L2)) (U : C(X, H2)) (x : X) :
    h3LiftContinuousMap a U x = h3GraphLift (a x, U x) := rfl

theorem h3ToL2_h3LiftContinuousMap {X : Type*} [TopologicalSpace X] (a : C(X, L2)) (U : C(X, H2))
    (h : ∀ x, ∂_{(1 : ℝ)} (a x : 𝓢'(ℝ, ℂ)) = (h2ToL2 (U x) : 𝓢'(ℝ, ℂ))) (x : X) :
    h3ToL2 (h3LiftContinuousMap a U x) = a x :=
  h3ToL2_h3GraphLift (a x) (U x) (h x)

theorem h3D1ToH2_h3LiftContinuousMap {X : Type*} [TopologicalSpace X] (a : C(X, L2)) (U : C(X, H2))
    (h : ∀ x, ∂_{(1 : ℝ)} (a x : 𝓢'(ℝ, ℂ)) = (h2ToL2 (U x) : 𝓢'(ℝ, ℂ))) (x : X) :
    h3D1ToH2 (h3LiftContinuousMap a U x) = U x :=
  h3D1ToH2_h3GraphLift (a x) (U x) (h x)

theorem norm_h3LiftContinuousMap_sub_le (T : ℝ≥0) (a b : Trajectory T) (U V : C(TimeInterval T, H2)) :
    ‖h3LiftContinuousMap a U - h3LiftContinuousMap b V‖ ≤ ‖a - b‖ +
      2 * physicalFrequencyScale⁻¹ * ‖U - V‖ := by
  have hc : 0 ≤ 2 * physicalFrequencyScale⁻¹ :=
    mul_nonneg (by norm_num) (inv_nonneg.mpr physicalFrequencyScale_pos.le)
  apply (ContinuousMap.norm_le _ (add_nonneg (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)))).mpr
  intro t
  rw [ContinuousMap.sub_apply, h3LiftContinuousMap_apply, h3LiftContinuousMap_apply]
  exact (norm_h3GraphLift_sub_le (a t) (b t) (U t) (V t)).trans
    (add_le_add ((a - b).norm_coe_le_norm t)
      (mul_le_mul_of_nonneg_left ((U - V).norm_coe_le_norm t) hc))

end KS
