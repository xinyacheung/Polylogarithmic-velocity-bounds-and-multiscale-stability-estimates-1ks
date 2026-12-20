import KS.Stability.Reverse.ActualChartMaterial
import KS.Stability.JointWalls.TiltedAncestorTest
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The extra physical material term is exactly β(U-u); it costs k⁴
when the observed drift costs k³. The old ancestor material sum is unaltered. -/
theorem joint_wall_tilted_ancestor_material {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
    (cert : ∀ i,ObservedAncestorProtection (j i))
    (s T l w v e a b c d o u β : ℝ) (ha : 0<a) (hab : a≤b)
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
        (v+e*y-physicalKSHeightSlope φ hφ z.1 z.2)/(w+e*(T-r))*planeY q (r,y)/2=
        -q (r,y)*((∑ i,(j i).θ/2*(physicalKSHeightLinearTerm φ hφ z.1 z.2-
          (j i).observedFootError 0 0 z+(j i).observedGeometry 0 0 z.1 z.2+
          (deriv ((j i).bareObservation 0 0 z.1) z.2)^2/2))+β*(physicalKSHeightSlope φ hφ z.1 z.2-u)) := by
  intro X q
  let F := fun t x => ∑ i,(j i).observe 0 0 x t
  let Fx := fun t => deriv (F t)
  obtain ⟨K,hK⟩ := finite_ancestor_rectangle_spatial j 0 0 a b c d ha hab htI hBuf
  have C := finite_ancestor_rectangle_slope_continuous j 0 0 a b c d ha hab htI hBuf
  have A := reverse_affine_pullback_ae s T l w v e _ (finite_observed_axes_ae j 0 0)
  have B := reverse_affine_pullback_ae s T l w v e _ (finite_ancestor_material j cert 0 0)
  filter_upwards [A,B] with r A B
  intro hw
  filter_upwards [A hw,B hw] with y A B
  intro hz hZ z
  have dt := A.1
  let tiltF := fun t x => F t x+β*(x-(o+u*t))
  let tiltX := fun t x => Fx t x+β
  let U := physicalKSHeightSlope φ hφ z.1 z.2
  have dt' := dt.add (((((hasDerivAt_id z.1).const_mul u).const_add o).const_sub z.2).const_mul β)
  have dx (t : ℝ) (ht : t∈Ioo a b) (x : ℝ) (hx : x∈Ioo c d) :
      HasDerivAt (tiltF t) (tiltX t x) x := by
    have H := ((hK t (mem_Icc_of_Ioo ht)).1 x (mem_Icc_of_Ioo hx)).hasDerivAt
    simpa only [tiltF,tiltX,Fx,F,Pi.add_def,id_eq,mul_one] using H.add (((hasDerivAt_id x).sub_const (o+u*t)).const_mul β)
  have h := reverse_affine_exp_material_at tiltF tiltX s T l w v e r y a b c d _
    U hz dt' dx ((C.continuousAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz)).add continuousAt_const) hw
  have material := B hZ
  simp only [physicalKSGalileanVelocity,zero_mul,add_zero,sub_zero] at material
  rw [dt.deriv] at material
  change _= -q (r,y)*_ at h
  apply h.trans
  congr 1
  dsimp only [tiltX,Fx,U,F,z,X] at *
  convert congrArg (fun z : ℝ => z+β*(physicalKSHeightSlope φ hφ (ancestorReverseChart s T l w v e (r,y)).1 (ancestorReverseChart s T l w v e (r,y)).2-u)) material using 1 <;> try rfl
  all_goals ring

theorem joint_wall_tilt_material_cost {U u β k : ℝ} (hk : 0≤k) (tilt : |β|≤k) (drift : |U-u|≤k^3) :
    |β*(U-u)|≤k^4 := by
  rw [abs_mul]
  exact (mul_le_mul tilt drift (abs_nonneg _) hk).trans_eq (by ring)
end KS.Stability