import KS.Stability.Clamped.Separable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open Set Filter MeasureTheory
open scoped Topology
namespace KS.Stability
/-- Pointwise differentiation on a compact spatial cell gives a derivative in
the uniform norm when the derivative field is jointly continuous. This uses
integration of the continuous derivative field, including the moving wall. -/
theorem wall_profile_time_derivative {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (H D : ℝ → C(X,ℝ)) (a b t : ℝ) (ht : t ∈ Ioo a b)
    (hD : Continuous D) (h : ∀ r ∈ Ioo a b,∀ y,HasDerivAt (fun s => H s y) (D r y) r) :
    HasDerivAt H (D t) t := by
  let G := fun u => (∫ r in t..u,D r)+H t
  have der : HasDerivAt G (D t) t :=
    (intervalIntegral.integral_hasDerivAt_right (a := t) (b := t) (hD.intervalIntegrable ..)
      (hD.stronglyMeasurableAtFilter volume _) hD.continuousAt).add_const _
  apply der.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
  ext y
  let L : C(X,ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ y
  have eqn := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t) (b := u)
    (f := fun s => H s y) (f' := fun s => D s y) (fun r hr => h r
      ⟨lt_of_lt_of_le (lt_min ht.1 hu.1) hr.1,lt_of_le_of_lt hr.2 (max_lt ht.2 hu.2)⟩ y)
    ((L.continuous.comp hD).intervalIntegrable ..)
  change H u y=L (∫ r in t..u,D r)+H t y
  rw [← L.intervalIntegral_comp_comm (hD.intervalIntegrable (μ := volume) t u)]
  change H u y=(∫ r in t..u,D r y)+H t y
  rw [eqn]; abel
end KS.Stability