import KS.Stability.PhysicalSpace.ActualFiniteFootError

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators Topology

namespace KS.Stability

/-- All five coefficients of the receiving layer are explicit in
its own physical rectangle. -/
structure PhysicalFiniteOwnRectangleFields {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) (c d : ℝ) : Prop where
  velocity : BoundedMeasurableOnRect (Icc j.a j.b ×ˢ Icc c d)
    (Function.uncurry (physicalKSGalileanVelocity φ hφ j.speed j.epoch))
  linearError : BoundedMeasurableOnRect (Icc j.a j.b ×ˢ Icc c d) j.ownLinearError
  footError : BoundedMeasurableOnRect (Icc j.a j.b ×ˢ Icc c d) j.ownFootError
  gapSlope : BoundedMeasurableOnRect (Icc j.a j.b ×ˢ Icc c d)
    (fun z => deriv (fun y => finiteClippedEnvelopeGap
      (physicalKSGalileanHeight φ hφ j.speed j.epoch) j.hab j.huv j.age (z.1,y)) z.2)
  geometry : BoundedMeasurableOnRect (Icc j.a j.b ×ˢ Icc c d)
    (finiteClippedEnvelopeGeometry
      (physicalKSGalileanHeight φ hφ j.speed j.epoch) j.hab j.huv j.age)

theorem PhysicalFiniteHeightLayer.actual_finite_rectangle_fields
    {φ : H1} {hφ} (j : PhysicalFiniteHeightLayer φ hφ)
    (c d : ℝ) (ha : 0 < j.a)
    (hBuf : Icc c d ⊆ Icc (j.u+4*j.age*(j.L : ℝ)) (j.v-4*j.age*(j.L : ℝ))) :
    PhysicalFiniteOwnRectangleFields j c d := by
  let S := Icc j.a j.b ×ˢ Icc c d
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hSubset : S ⊆ Icc j.a j.b ×ˢ (univ : Set ℝ) := Set.prod_mono_right (subset_univ _)
  have hD := j.observedGapSlope_bounded j.speed j.epoch S
  have hG := j.observedGeometry_bounded j.speed j.epoch (S := S) (fun z hz => hz.1)
  refine ⟨BoundedMeasurableOnRect.of_continuousOn_compact hS ((j.ownVelocity_continuousOn ha).mono hSubset),
    j.ownLinearError_bounded_on_rect c d ha,
    j.ownFootError_bounded_on_rect c d ha hBuf,hD.congr ?_,hG.congr ?_⟩
  · intro z hz
    unfold PhysicalFiniteHeightLayer.bareObservation
    simp only [add_sub_cancel_right]
  · intro z hz
    unfold PhysicalFiniteHeightLayer.observedGeometry
    simp only [add_sub_cancel_right]


end KS.Stability
