import KS.Stability.PhysicalSpace.ActualMovingFiniteRectangleTime
import KS.Stability.FiniteIntervals.ReceivingLayerSum

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators

namespace KS.Stability

/-- The non-generator part of the actual signed time density before
cancelling transport with the spatial source. Its three terms retain
the genuine right and left foot data. -/
noncomputable def actualMovingFiniteRectangleMaterial
    {n : ℕ} (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (cur : PhysicalFiniteHeightLayer φ hφ)
    (z : ℝ × ℝ) : ℝ :=
  let H := physicalKSGalileanHeight φ hφ cur.speed cur.epoch
  let U := physicalKSGalileanVelocity φ hφ cur.speed cur.epoch
  let e := fun t x => physicalKSHeightLinearTerm φ hφ t (x+cur.speed*(t-cur.epoch))
  let f := finiteClippedEnvelopeGap H cur.hab cur.huv cur.age
  let l := z.2-gapRayLength f (-1) z
  let r := z.2+gapRayLength f 1 z
  let w := (z.2-l)/(r-l)
  let ec := (1-w)*e z.1 l+w*e z.1 r
  let d := deriv (fun y => f (z.1,y)) z.2
  let A := fun t => ∑ i,(j i).observe cur.speed cur.epoch z.2 t
  (-deriv A z.1+cur.θ/2*(U z.1 z.2*d-(e z.1 z.2-ec+d^2/2))-
    cur.θ/2*finiteClippedEnvelopeGeometry H cur.hab cur.huv cur.age z)

/-- No transport or endpoint term is dropped when opening the time
density into the physical source and the actual material coefficient. -/
theorem actualMovingFiniteRectangleDensity_eq_source_add_material {n : ℕ}
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T,H1)) (ρ : Schwartz) (χ : ℝ → ℝ)
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (cur : PhysicalFiniteHeightLayer φ hφ)
    (t x : ℝ) :
    let B := fun y => ∑ i,(Fin.cons (α := fun _ => PhysicalFiniteHeightLayer φ hφ) cur j i).observe cur.speed cur.epoch y t
    let V := linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ) t
    let y := x+cur.speed*(t-cur.epoch)
    let Y := Real.exp (-B x)*(χ x*V y)
    let Q := Real.exp (-B x)*Y
    let J := χ x*((linearizedHeightWeakRHS φ hφ s T P (centeredLinearizedHeightKernel ρ y) (t-s)).re+
      cur.speed*deriv V y)
    actualMovingFiniteRectangleDensity φ hφ s T P₀ P ρ χ j cur (t,x) =
      J*Q+actualMovingFiniteRectangleMaterial φ hφ j cur (t,x)*Y^2 := by
  dsimp only [actualMovingFiniteRectangleDensity,actualMovingFiniteRectangleMaterial]
  rw [sum_observe_cons_receiving]
  ring


end KS.Stability
