import KS.Stability.Estimates.RealHeightExtension
import KS.Stability.PhysicalSpace.FlowLinear

open MeasureTheory
open scoped NNReal
namespace KS.Stability

noncomputable abbrev HeightData := realL2Space.comap (h1ToL2.restrictScalars ℝ).toLinearMap

variable (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s T : ℝ≥0)

noncomputable def chosenFlow (a : HeightData) : C(TimeInterval T,H1) :=
  (exists_physical_linearizedHeight_finite φ hφ s T a a.property).choose

theorem chosenFlow_spec (a : HeightData) :
    IsPhysicalLinearizedHeight φ hφ s T a (chosenFlow φ hφ s T a) :=
  (exists_physical_linearizedHeight_finite φ hφ s T a a.property).choose_spec

set_option maxHeartbeats 1300000 in
noncomputable def physicalFlowMap : HeightData →ₗ[ℝ] C(TimeInterval T,L2) where
  toFun a := ⟨fun t => h1ToL2 (chosenFlow φ hφ s T a t),
    h1ToL2.continuous.comp (chosenFlow φ hφ s T a).continuous⟩
  map_add' a b := by
    have H := physicalLinearizedHeight_unique_finite φ hφ s T (a+b) _ _
      (chosenFlow_spec φ hφ s T (a+b))
      (flow_add (chosenFlow_spec φ hφ s T a) (chosenFlow_spec φ hφ s T b))
    ext t : 1
    change h1ToL2 (chosenFlow φ hφ s T (a+b) t) = _
    rw [H]
    exact h1ToL2.map_add (chosenFlow φ hφ s T a t) (chosenFlow φ hφ s T b t)
  map_smul' r a := by
    have H := physicalLinearizedHeight_unique_finite φ hφ s T (r • (a : H1)) _ _
      (chosenFlow_spec φ hφ s T (r • a)) (flow_smul (chosenFlow_spec φ hφ s T a) r)
    ext t : 1
    change h1ToL2 (chosenFlow φ hφ s T (r • a) t) = _
    rw [H]
    exact h1ToL2.map_smul_of_tower r (chosenFlow φ hφ s T a t)

/-- Extends the physical solution path uniformly over the entire window,
agreeing with every weak solution on its real H¹ trace. -/
theorem actual_window_extension (C : ℝ)
    (h : ∀ (a : HeightData) (P : C(TimeInterval T,H1)), IsPhysicalLinearizedHeight φ hφ s T a P →
      ∀ t, ‖h1ToL2 (P t)‖ ≤ C*‖h1ToL2 a‖) :
    ∃ U : realL2Space →L[ℝ] C(TimeInterval T,L2),
      (∀ (a : HeightData) (P : C(TimeInterval T,H1)), IsPhysicalLinearizedHeight φ hφ s T a P →
        ∀ t, U (realHeightTrace a) t = h1ToL2 (P t)) ∧ ∀ f, ‖U f‖ ≤ C*‖f‖ := by
  obtain ⟨U,hu,hB⟩ := extend_real_height_trace (physicalFlowMap φ hφ s T) C (by
    intro a
    apply (ContinuousMap.norm_le _ (by
      have H := h a _ (chosenFlow_spec φ hφ s T a) (initialTime T)
      exact (norm_nonneg _).trans H)).mpr
    exact h a _ (chosenFlow_spec φ hφ s T a))
  refine ⟨U,?_,hB⟩
  intro a P hP t
  rw [hu]
  change h1ToL2 (chosenFlow φ hφ s T a t) = h1ToL2 (P t)
  rw [physicalLinearizedHeight_unique_finite _ _ _ _ _ _ _ (chosenFlow_spec φ hφ s T a) hP]

end KS.Stability