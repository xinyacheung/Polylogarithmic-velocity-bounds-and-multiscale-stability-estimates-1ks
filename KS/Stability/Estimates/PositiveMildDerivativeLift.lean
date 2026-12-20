import KS.Regularity.MildHigherRegularity

open MeasureTheory SchwartzMap LineDeriv
open scoped NNReal ContDiff

namespace KS.Stability

/-- On the same positive-time mild trajectory, the existing second
derivative lift supplies the missing third weak derivative needed to
identify the first derivative as a continuous H² trajectory. -/
theorem exists_mildD1H2Trajectory (η : ℝ) (δ T : ℝ≥0)
    (hδ : 0 < δ) (hδT : δ ≤ T) (f : L2) (u : Trajectory T)
    (hu : IsWeightedMildSolution η T f u) :
    let U := mildH2TrajectoryFrom η δ T hδ f u
    let V := mildD2H2Trajectory η δ T hδ hδT f u
    ∃ W : C(Set.Icc (δ : ℝ) (T : ℝ), H2), ∀ t,
      h2ToL2 (W t) = h2D1 (U t) ∧ h2D2 (W t) = h2D1 (V t) := by
  dsimp only
  let U := mildH2TrajectoryFrom η δ T hδ f u
  let V := mildD2H2Trajectory η δ T hδ hδT f u
  have hgraph (t : Set.Icc (δ : ℝ) (T : ℝ)) :
      ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (h2D1 (U t) : 𝓢'(ℝ, ℂ))) =
        (h2D1 (V t) : 𝓢'(ℝ, ℂ)) := by
    rw [h2D1_toDistribution, h2D1_toDistribution,
      h2ToL2_mildD2H2Trajectory η δ T hδ hδT f u hu, h2D2_toDistribution]
  let W : Set.Icc (δ : ℝ) (T : ℝ) → H2 :=
    fun t => liftH2 (h2D1 (U t)) (h2D1 (V t)) (hgraph t)
  have he (t : Set.Icc (δ : ℝ) (T : ℝ)) :
      W t = (BesselPotentialSpace.toLpₗᵢ ℝ ℂ 2 2).symm
        (h2D1 (U t) - (physicalFrequencyScale^2)⁻¹ • h2D1 (V t)) := by
    apply (BesselPotentialSpace.toLpₗᵢ ℝ ℂ 2 2).injective
    rw [LinearIsometryEquiv.apply_symm_apply,BesselPotentialSpace.toLpₗᵢ_apply]
    rfl
  have hc : Continuous W := by
    rw [funext he]
    exact (BesselPotentialSpace.toLpₗᵢ ℝ ℂ 2 2).symm.continuous.comp
      ((h2D1.continuous.comp U.continuous).sub
        ((h2D1.continuous.comp V.continuous).const_smul ((physicalFrequencyScale^2)⁻¹ : ℝ)))
  exact ⟨⟨W,hc⟩,fun t => ⟨h2ToL2_liftH2 _ _ (hgraph t),h2D2_liftH2 _ _ (hgraph t)⟩⟩


end KS.Stability
