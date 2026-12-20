import KS.Stability.FiniteIntervals.MaterialAtContact
import KS.Stability.PhysicalSpace.ActualFiniteAncestorWeight

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators

namespace KS.Stability

/-- All finite-gap time derivatives used in the material equation are
genuine at a product-full set. Clipping is used only for the envelope
representative, and the proof uses the fixed-space time Lipschitz bound. -/
theorem finiteClippedEnvelopeGap_ae_prod_time_differentiable {H : ℝ → ℝ → ℝ}
    {a b u v h : ℝ} {K L : NNReal} (hab : a ≤ b) (huv : u ≤ v)
    (hh : 0 < h)
    (hT : ∀ y ∈ Icc u v, LipschitzOnWith K (fun t => H t y) (Icc a b))
    (hH : ∀ t ∈ Icc a b, ∀ y ∈ Icc u v, ∀ z ∈ Icc u v,
      |H t y-H t z| ≤ (L : ℝ)*|y-z|) :
    let f := finiteClippedEnvelopeGap H hab huv h
    ∀ᵐ z ∂((volume : Measure ℝ).prod volume),
      DifferentiableAt ℝ (fun τ => f (τ,z.2)) z.1 := by
  dsimp only
  let f := finiteClippedEnvelopeGap H hab huv h
  have hc := (finiteClippedEnvelopeRays_measurable H hab huv hh hT hH).1
  have hC : Continuous (Function.uncurry (fun x t => f (t,x))) :=
    (hc.comp continuous_swap).congr (by rintro ⟨x,t⟩; rfl)
  have he : MeasurableSet {z : ℝ × ℝ | DifferentiableAt ℝ (fun τ => f (τ,z.1)) z.2} :=
    measurableSet_of_differentiableAt_with_param ℝ hC
  have hA : ∀ᵐ z ∂((volume : Measure ℝ).prod volume),
      DifferentiableAt ℝ (fun τ => f (τ,z.1)) z.2 := by
    apply (Measure.ae_prod_iff_ae_ae he).2
    exact Eventually.of_forall fun x =>
      (finiteClippedEnvelopeGap_time_lipschitz (x := x) H hab huv hh hT hH).ae_differentiableAt_real
  exact (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae hA


end KS.Stability
