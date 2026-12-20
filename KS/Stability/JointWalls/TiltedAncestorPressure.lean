import KS.Stability.JointWalls.TiltedAncestorMaterial
import KS.Stability.Estimates.StoppedActualSignedPressure
import KS.Stability.Clamped.ReverseActualAncestorProtection
import KS.Stability.PhysicalSpace.ActualFiniteMaterialSum
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
theorem joint_wall_tilted_ancestor_pressure {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
    (cert : ∀ i,ObservedAncestorProtection (j i))
    (s T l w v e o u β a b c d : ℝ) (ha : 0<a) (hab : a≤b)
    (htI : ∀ i t,t∈Icc a b → t∈Icc (j i).a (j i).b)
    (hBuf : ∀ i t,t∈Icc a b → ∀ x∈Icc c d,
      x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ))) :
    let X := ancestorReverseChart s T l w v e
    let q := fun z => Real.exp (2*jointAncestorDaviesPotential j s T l w v e o u β z)
    ∀ᵐ r ∂(volume:Measure ℝ),w+e*(T-r)≠0 →
      ∀ᵐ y ∂(volume:Measure ℝ),X (r,y)∈Ioo a b ×ˢ Ioo c d →
      (∀ i,X (r,y)∈(cert i).domain 0 0) →
      let z := X (r,y)
      planeT q (r,y)/2+
        (v+e*y-physicalKSHeightSlope φ hφ z.1 z.2)/(w+e*(T-r))*planeY q (r,y)/2+
        q (r,y)*deriv (physicalKSHeightSlope φ hφ z.1) z.2/2=
        q (r,y)*(physicalFiniteSignedWeakPressure j 0 0 z-β*(physicalKSHeightSlope φ hφ z.1 z.2-u)) := by
  intro X q
  filter_upwards [joint_wall_tilted_ancestor_material j cert s T l w v e a b c d o u β ha hab htI hBuf] with r hr
  intro hw
  filter_upwards [hr hw] with y H
  intro hz hD z
  have E := H hz hD
  change _+_= -q (r,y)*_ at E
  rw [E]
  simp only [physicalFiniteSignedWeakPressure,zero_mul,add_zero,sub_zero]
  dsimp only [z]
  ring

end KS.Stability
