import KS.Stability.Estimates.PositiveMildSquareLift

open MeasureTheory SchwartzMap LineDeriv
open scoped NNReal ContDiff

namespace KS.Stability

private def projectH2 {α : Type*} [TopologicalSpace α]
    (p : H2 →L[ℂ] L2) (G : C(α,H2)) : C(α,L2) :=
  ⟨fun t => p (G t),p.continuous.comp G.continuous⟩

private theorem h2D1_linear_lift (η : ℝ) (s : ℝ≥0) (hs : 0 < s) (f : L2) :
    h2D1 (evolutionL2ToH2 η s hs f) = evolutionD1 η s hs f := by
  apply l2_toDistribution_injective
  change (h2D1 (evolutionL2ToH2 η s hs f) : 𝓢'(ℝ, ℂ)) = _
  rw [h2D1_toDistribution,h2ToL2_evolutionL2ToH2,distribution_derivative_evolution]

private theorem evolutionD2_shift_derivative (η : ℝ) (s : ℝ≥0) (hs : 0 < s) (G : H2) :
    evolutionD2 η s hs (h2ToL2 G) = evolutionD1 η s hs (h2D1 G) := by
  apply l2_toDistribution_injective
  change (evolutionD2 η s hs (h2ToL2 G) : 𝓢'(ℝ, ℂ)) =
    (evolutionD1 η s hs (h2D1 G) : 𝓢'(ℝ, ℂ))
  rw [← distribution_derivative_evolutionD1, evolutionD1_h2ToL2,
    distribution_derivative_evolution]

private theorem h2TailIntegral_shift_derivative (η : ℝ) {a T : ℝ≥0} (haT : a ≤ T)
    (G : C(Set.Icc (a : ℝ) (T : ℝ), H2)) (t : Set.Icc (a : ℝ) (T : ℝ)) :
    h2D1 (h2TailIntegral η haT (projectH2 h2ToL2 G) t) =
      h2ToL2 (h2TailIntegral η haT (projectH2 h2D1 G) t) := by
  rw [h2D1_h2TailIntegral,h2ToL2_h2TailIntegral]
  apply intervalIntegral.integral_congr
  intro s _
  by_cases hs : s < (t : ℝ)
  · rw [tailDerivativeIntegrand,dite_eq_left hs,tailDerivativeIntegrand,dite_eq_left hs]
    congr 1
    exact evolutionD2_shift_derivative _ _ _ _
  · simp [tailDerivativeIntegrand,hs]

/-- Fourth-order positive-time regularization of the same solution.
The third derivative has a continuous H² lift, giving positive-time
fourth and fifth weak derivatives on the original mild trajectory. -/
theorem exists_mildD3H2Trajectory (η : ℝ) (δ T : ℝ≥0)
    (hδ : 0 < δ) (hδT : δ ≤ T) (f : L2) (u : Trajectory T)
    (hu : IsWeightedMildSolution η T f u) :
    ∃ Z : C(Set.Icc (δ : ℝ) (T : ℝ), H2), ∀ t,
      h2ToL2 (Z t) = mildD3Trajectory η δ T hδ hδT f u t := by
  let a := δ/2
  have ha : 0 < a := half_pos hδ
  have haδ : a < δ := half_lt_self hδ
  have haT : a ≤ T := haδ.le.trans hδT
  let V := mildD2H2Trajectory η a T ha haT f u
  let E := linearH2TailLift η a δ T haδ hδT (h2D1 (V (h2TailStartTime haT)))
  obtain ⟨G,hG⟩ := exists_mildSquareSecondH2Trajectory η a T ha haT f u hu
  let Z := E-(h2TailIntegral η haT (projectH2 h2D1 G)).comp
    (includeH2TailInterval a δ T haδ.le)
  refine ⟨Z,fun t => ?_⟩
  let tₐ := includeH2TailInterval a δ T haδ.le t
  have hdata : projectH2 h2ToL2 G =
      h2TailSquareData h2D2 (mildH2TrajectoryFrom η a T ha f u) := by
    apply ContinuousMap.ext
    intro s
    exact hG s
  change h2ToL2 (E t - h2TailIntegral η haT (projectH2 h2D1 G) tₐ) =
    h2D1 (mildD2H2TrajectoryFrom η a δ T ha haδ hδT f u t)
  rw [mildD2H2TrajectoryFrom_apply,map_sub,map_sub,← hdata,
    h2TailIntegral_shift_derivative,h2D1_linear_lift]
  change h2ToL2 (linearH2TailLift η a δ T haδ hδT (h2D1 (V (h2TailStartTime haT))) t) - _ = _
  rw [linearH2TailLift_apply,h2ToL2_evolutionL2ToH2,← evolutionD1_h2ToL2,
    h2ToL2_mildD2H2Trajectory η a T ha haT f u hu]


end KS.Stability
