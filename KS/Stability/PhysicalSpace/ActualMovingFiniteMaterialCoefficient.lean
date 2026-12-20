import KS.Stability.PhysicalSpace.ActualMovingFiniteRectangleSlots
import KS.Stability.PhysicalSpace.ActualFiniteRectangleFields
import KS.Stability.FiniteIntervals.AncestorUniformTimeModulus

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators

namespace KS.Stability

/-- Bounded measurable representative of the actual finite material
coefficient used in the time trace and the spatial weak-jet limit. -/
theorem actualMovingFiniteRectangleMaterial_bounded_on_rect {n : ℕ}
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (cur : PhysicalFiniteHeightLayer φ hφ)
    (c d : ℝ) (ha : 0 < cur.a)
    (hBuf : Icc c d ⊆ Icc (cur.u+4*cur.age*(cur.L : ℝ)) (cur.v-4*cur.age*(cur.L : ℝ))) :
    BoundedMeasurableOnRect (Icc cur.a cur.b ×ˢ Icc c d)
      (actualMovingFiniteRectangleMaterial φ hφ j cur) := by
  let a := cur.a
  let b := cur.b
  let h := cur.age
  let rect := Icc a b ×ˢ Icc c d
  let p := cur.speed
  let s₀ := cur.epoch
  let H := physicalKSGalileanHeight φ hφ p s₀
  let U := physicalKSGalileanVelocity φ hφ p s₀
  let f := finiteClippedEnvelopeGap H cur.hab cur.huv h
  let shift := fun z : ℝ × ℝ => z.2+p*(z.1-s₀)
  let e := fun z : ℝ × ℝ => physicalKSHeightLinearTerm φ hφ z.1 (shift z)
  let l := fun z : ℝ × ℝ => z.2-gapRayLength f (-1) z
  let r := fun z : ℝ × ℝ => z.2+gapRayLength f 1 z
  let w := fun z : ℝ × ℝ => (z.2-l z)/(r z-l z)
  let ec := fun z : ℝ × ℝ => (1-w z)*e (z.1,l z)+w z*e (z.1,r z)
  let D := fun z : ℝ × ℝ => deriv (fun y => f (z.1,y)) z.2
  let A := fun x t => ∑ i,(j i).observe p s₀ x t
  let Aₜ := fun z : ℝ × ℝ => deriv (A z.2) z.1
  let G := finiteClippedEnvelopeGeometry H cur.hab cur.huv h
  obtain ⟨hUB,heB,hEc,hDb,hGb⟩ := cur.actual_finite_rectangle_fields c d ha hBuf
  have hAC : Continuous (fun z : ℝ × ℝ => A z.2 z.1) :=
    continuous_finsetSum _ (fun i _ => (j i).observe_joint_continuous p s₀)
  have hAt : BoundedMeasurableOnRect rect Aₜ := by
    have hA' : Continuous (Function.uncurry A) := (hAC.comp continuous_swap).congr (by rintro ⟨x,t⟩; rfl)
    have hM : Measurable (fun z : ℝ × ℝ => deriv (A z.1) z.2) :=
      measurable_deriv_with_param (f := A) hA'
    have hSwap : Measurable ((fun z : ℝ × ℝ => deriv (A z.1) z.2) ∘ Prod.swap) :=
      hM.comp measurable_swap
    have hM' : Measurable Aₜ := hSwap
    obtain ⟨K,hK⟩ := physicalFiniteObservedLayers_uniform_time_lipschitz j p s₀
    refine ⟨Aₜ,hM',fun _ _ => rfl,(K : ℝ),K.coe_nonneg,?_⟩
    intro z _
    rw [←Real.norm_eq_abs]
    exact norm_deriv_le_of_lipschitz (x₀ := z.1) (hK z.2)
  have hD₂ := (hDb.mul hDb).congr (fun z _ => (pow_two (D z)).symm)
  have hDhalf : BoundedMeasurableOnRect rect (fun z => (D z)^2/2) :=
    (hD₂.mul (BoundedMeasurableOnRect.const (1/2))).congr (fun z _ => by ring)
  have hM := hAt.neg.add ((BoundedMeasurableOnRect.const (cur.θ/2)).mul
    ((hUB.mul hDb).sub ((heB.sub hEc).add hDhalf)))
  exact (hM.sub ((BoundedMeasurableOnRect.const (cur.θ/2)).mul hGb)).congr (by intro z _; rfl)


end KS.Stability
