import KS.Stability.Reverse.ActualChartPressure
import KS.Stability.Estimates.WeakTestDensityLimit
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
theorem reverse_actual_pressure_in_energy {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
    (cert : ∀ i,ObservedAncestorProtection (j i))
    (s T l w v e a b c d : ℝ) (ha : 0<a) (hab : a≤b)
    (htI : ∀ i t,t∈Icc a b → t∈Icc (j i).a (j i).b)
    (hBuf : ∀ i t,t∈Icc a b → ∀ x∈Icc c d,
      x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ))) :
    let X := ancestorReverseChart s T l w v e
    let q := actualAncestorReverseWeight j s T l w v e
    ∀ᵐ r ∂(volume:Measure ℝ),w+e*(T-r)≠0 →
      (∀ y∈Ioo (0:ℝ) 1,X (r,y)∈Ioo a b ×ˢ Ioo c d) →
      (∀ y∈Ioo (0:ℝ) 1,∀ i,X (r,y)∈(cert i).domain 0 0) →
      ∀ P : CellL2,
        roughCellPair (fun y =>
          let z := X (r,y)
          planeT q (r,y)/2+
            (v+e*y-physicalKSHeightSlope φ hφ z.1 z.2)/(w+e*(T-r))*planeY q (r,y)/2+
              q (r,y)*deriv (physicalKSHeightSlope φ hφ z.1) z.2/2) P P =
        roughCellPair (fun y => q (r,y)*physicalFiniteSignedWeakPressure j 0 0 (X (r,y))) P P := by
  intro X q
  filter_upwards [reverse_actual_chart_pressure j cert s T l w v e a b c d ha hab htI hBuf] with r Q
  intro hw cover dom P
  apply integral_congr_ae (μ := cellMeasure)
  change ∀ᵐ y ∂(volume.restrict (Ioc (0:ℝ) 1)),_
  rw [←restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_of_ae (s := Ioo (0:ℝ) 1) (Q hw),ae_restrict_mem measurableSet_Ioo] with y H hy
  exact congrArg (fun z : ℝ => z*(P y*P y)) (H (cover y hy) (dom y hy))

end KS.Stability
