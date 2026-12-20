import KS.Stability.PhysicalSpace.ActualFiniteMaterialAbsorption
import KS.Stability.FiniteIntervals.AncestorTimeCoefficient

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators

namespace KS.Stability

/-- In the receiving frame the current contribution is exactly the finite
gap of that frame. This equality holds before taking either derivative. -/
theorem PhysicalFiniteHeightLayer.observe_in_own_frame {φ : H1} {hφ}
    (cur : PhysicalFiniteHeightLayer φ hφ) (t x : ℝ) :
    cur.observe cur.speed cur.epoch x t = cur.θ *
      finiteClippedEnvelopeGap
        (physicalKSGalileanHeight φ hφ cur.speed cur.epoch) cur.hab cur.huv cur.age (t,x)/2 := by
  unfold PhysicalFiniteHeightLayer.observe
  rw [add_sub_cancel_right]
  ring

/-- Append the receiving layer once, with the same physical time and
spatial point as in the two-ended material trace. -/
theorem sum_observe_cons_receiving {n : ℕ} {φ : H1} {hφ}
    (cur : PhysicalFiniteHeightLayer φ hφ)
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (t x : ℝ) :
    (∑ i, (Fin.cons (α := fun _ => PhysicalFiniteHeightLayer φ hφ) cur j i).observe cur.speed cur.epoch x t) =
      (∑ i, (j i).observe cur.speed cur.epoch x t) +
        cur.θ * finiteClippedEnvelopeGap
          (physicalKSGalileanHeight φ hφ cur.speed cur.epoch) cur.hab cur.huv cur.age (t,x)/2 := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [cur.observe_in_own_frame,add_comm]

/-- The receiving layer's transport derivative cancels exactly against
its spatial drift term. The remaining transport term acts on ancestors. -/
theorem sum_observe_cons_receiving_transport {n : ℕ} {φ : H1} {hφ}
    (cur : PhysicalFiniteHeightLayer φ hφ)
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (t x U q m : ℝ)
    (hAnc : DifferentiableAt ℝ (fun y => ∑ i,(j i).observe cur.speed cur.epoch y t) x)
    (hCur : DifferentiableAt ℝ (fun y => finiteClippedEnvelopeGap
      (physicalKSGalileanHeight φ hφ cur.speed cur.epoch) cur.hab cur.huv cur.age (t,y)) x) :
    let A := fun y => ∑ i,(j i).observe cur.speed cur.epoch y t
    let B := fun y => ∑ i,(Fin.cons (α := fun _ => PhysicalFiniteHeightLayer φ hφ) cur j i).observe cur.speed cur.epoch y t
    let d := deriv (fun y => finiteClippedEnvelopeGap
      (physicalKSGalileanHeight φ hφ cur.speed cur.epoch) cur.hab cur.huv cur.age (t,y)) x
    (q/2-U*deriv B x)+cur.θ/2*(U*d-m) =
      q/2-U*deriv A x-cur.θ/2*m := by
  dsimp only
  have he := funext (sum_observe_cons_receiving cur j t)
  rw [he]
  have hD := hAnc.hasDerivAt.fun_add (hCur.hasDerivAt.const_mul (cur.θ/2))
  have hEq : (fun y => (∑ i,(j i).observe cur.speed cur.epoch y t)+cur.θ/2*
      finiteClippedEnvelopeGap
        (physicalKSGalileanHeight φ hφ cur.speed cur.epoch) cur.hab cur.huv cur.age (t,y)) =
      (fun y => (∑ i,(j i).observe cur.speed cur.epoch y t)+cur.θ*
      finiteClippedEnvelopeGap
        (physicalKSGalileanHeight φ hφ cur.speed cur.epoch) cur.hab cur.huv cur.age (t,y)/2) := by
    funext y
    ring
  rw [hEq] at hD
  rw [hD.deriv]
  ring


end KS.Stability
