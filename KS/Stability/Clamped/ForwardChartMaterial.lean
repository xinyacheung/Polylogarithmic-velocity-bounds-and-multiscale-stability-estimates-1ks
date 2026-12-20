import KS.Stability.Clamped.ForwardActualMaterial
import KS.Stability.PhysicalSpace.ActualFiniteMaterialSum
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
theorem actual_forward_chart_material {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
    (cert : ∀ i,ObservedAncestorProtection (j i))
    (s l w v e a b c d : ℝ) (ha : 0<a) (hab : a≤b)
    (htI : ∀ i t,t∈Icc a b → t∈Icc (j i).a (j i).b)
    (hBuf : ∀ i t,t∈Icc a b → ∀ x∈Icc c d,
      x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ))) :
    let X := ancestorForwardChart s l w v e
    let q := actualAncestorForwardWeight j s l w v e
    ∀ᵐ r ∂(volume:Measure ℝ),w+e*r≠0 →
      ∀ᵐ y ∂(volume:Measure ℝ),X (r,y)∈Ioo a b ×ˢ Ioo c d →
      (∀ i,X (r,y)∈(cert i).domain 0 0) →
      let z := X (r,y)
      planeT q (r,y)/2-
        (v+e*y-physicalKSHeightSlope φ hφ z.1 z.2)/(w+e*r)*planeY q (r,y)/2=
        -q (r,y)*(∑ i,(j i).θ/2*(physicalKSHeightLinearTerm φ hφ z.1 z.2-
          (j i).observedFootError 0 0 z+(j i).observedGeometry 0 0 z.1 z.2+
          (deriv ((j i).bareObservation 0 0 z.1) z.2)^2/2)) := by
  intro X q
  let F := fun t x => ∑ i,(j i).observe 0 0 x t
  let Fx := fun t => deriv (F t)
  obtain ⟨K,hK⟩ := finite_ancestor_rectangle_spatial j 0 0 a b c d ha hab htI hBuf
  have C := finite_ancestor_rectangle_slope_continuous j 0 0 a b c d ha hab htI hBuf
  have A := actual_forward_affine_pullback_ae s l w v e _ (finite_observed_axes_ae j 0 0)
  have B := actual_forward_affine_pullback_ae s l w v e _ (finite_ancestor_material j cert 0 0)
  filter_upwards [A,B] with r A B
  intro hw
  filter_upwards [A hw,B hw] with y A B
  intro hz hZ z
  have dt := A.1
  have h := actual_forward_affine_exp_material_at F Fx s l w v e r y a b c d _
    (physicalKSHeightSlope φ hφ z.1 z.2) hz dt
    (fun t ht x hx => ((hK t (mem_Icc_of_Ioo ht)).1 x (mem_Icc_of_Ioo hx)).hasDerivAt)
    (C.continuousAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz)) hw
  have material := B hZ
  simp only [physicalKSGalileanVelocity,zero_mul,add_zero,sub_zero] at material
  rw [dt.deriv] at material
  have weight : (fun z => Real.exp ((-2)*F (X z).1 (X z).2))=q := by
    funext ξ
    change Real.exp ((-2)*F (X ξ).1 (X ξ).2)=Real.exp (2*(-F (X ξ).1 (X ξ).2))
    congr 1
    ring
  dsimp only at h
  rw [weight] at h
  have point : Real.exp ((-2)*F (ancestorForwardChart s l w v e (r,y)).1
      (ancestorForwardChart s l w v e (r,y)).2)=q (r,y) := congrFun weight (r,y)
  rw [point] at h
  change _= -q (r,y)*_ at h
  exact h.trans (congrArg (fun z : ℝ => -q (r,y)*z) material)
end KS.Stability
