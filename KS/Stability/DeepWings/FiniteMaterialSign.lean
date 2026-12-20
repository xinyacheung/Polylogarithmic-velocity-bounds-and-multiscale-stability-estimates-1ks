import KS.Stability.FiniteIntervals.MaterialAtContact
import KS.Stability.PhysicalSpace.ActualPhysicalSpatialJetsMeasurable
import KS.Stability.DeepWings.FiniteEnvelopeTransport
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal
namespace KS.Stability

/-- In the actual finite receiver, the gap material law has a negative
square along the true envelope slope. It also holds at contact.
The Galilean receiver is the one used to define both real feet. -/
theorem PhysicalFiniteHeightLayer.wing_material_sign {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) {c d : ℝ} (ap : 0<j.a) (Lp : 0<j.L)
    (inner : Ioo c d⊆Ioo (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ)))
    (buffer : ∀ x∈Ioo c d,∀ y,|y-x|≤4*j.age*(j.L:ℝ) →
      y∈Icc (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ)))
    (K : ℝ) (slope : ∀ t∈Ioo j.a j.b,∀ x∈Ioo j.u j.v,∀ y∈Ioo j.u j.v,
      |physicalKSGalileanVelocity φ hφ j.speed j.epoch t x-
        physicalKSGalileanVelocity φ hφ j.speed j.epoch t y|≤K*|x-y|) :
    let H := physicalKSGalileanHeight φ hφ j.speed j.epoch
    let _U := physicalKSGalileanVelocity φ hφ j.speed j.epoch
    let e := fun t x => physicalKSHeightLinearTerm φ hφ t (x+j.speed*(t-j.epoch))
    let f := finiteClippedEnvelopeGap H j.hab j.huv j.age
    let p := fun t => deriv (twoFootEnvelopeIn (H t) j.age j.u j.v)
    let l := fun z : ℝ × ℝ => z.2-gapRayLength f (-1) z
    let r := fun z : ℝ × ℝ => z.2+gapRayLength f 1 z
    let w := fun z : ℝ × ℝ => (z.2-l z)/(r z-l z)
    let e_c := fun z : ℝ × ℝ => (1-w z)*e z.1 (l z)+w z*e z.1 (r z)
    let Dₜ := fun z : ℝ × ℝ => deriv (fun s => f (s,z.2)) z.1
    let Dₓ := fun z : ℝ × ℝ => deriv (fun y => f (z.1,y)) z.2
    ∀ᵐ z ∂(volume.prod volume : Measure (ℝ × ℝ)),z∈Ioo j.a j.b ×ˢ Ioo c d →
      Dₜ z+p z.1 z.2*Dₓ z =
        e z.1 z.2-e_c z+finiteClippedEnvelopeGeometry H j.hab j.huv j.age z-(Dₓ z)^2/2 := by
  intro H U e f p l r w ec Dt Dx
  have hx (t : ℝ) (ht : t∈Ioo j.a j.b) (y : ℝ) (_ : y∈Ioo j.u j.v) :
      HasDerivAt (H t) (U t y) y :=
    hasDerivAt_physicalKSGalileanHeight_space φ hφ j.speed j.epoch t y (ap.trans ht.1)
  have ht (t : ℝ) (ht : t∈Ioo j.a j.b) (y : ℝ) (_ : y∈Ioo j.u j.v) :
      HasDerivAt (fun s => H s y) (e t y-(U t y)^2/2) t :=
    hasDerivAt_physicalKSGalileanHeight_time φ hφ j.speed j.epoch (ap.trans ht.1) y
  have mat := finiteTwoFoot_ae_prod_material_including_contact j.hab j.huv j.hAge Lp
    inner buffer j.spaceLip j.timeLip ht hx
    (physicalKSGalileanVelocity_measurable φ hφ j.speed j.epoch)
    (physicalKSGalileanLinearError_measurable φ hφ j.speed j.epoch)
  filter_upwards [mat] with z eq hz
  have Eq : Dt z+U z.1 z.2*Dx z=
      e z.1 z.2-ec z+finiteClippedEnvelopeGeometry H j.hab j.huv j.age z+(Dx z)^2/2 := eq hz
  have time : z.1∈Icc j.a j.b := Ioo_subset_Icc_self hz.1
  have Hx := finiteTwoFoot_wing_transport j.huv j.hAge j.L.coe_nonneg (j.spaceLip z.1 time)
    (hx z.1 hz.1) (slope z.1 hz.1) z.2 (inner hz.2)
  have d0 : HasDerivAt (fun y => f (z.1,y)) (U z.1 z.2-p z.1 z.2) z.2 := by
    apply Hx.2.1.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (inner hz.2).1 (inner hz.2).2] with x hx'
    exact finiteClippedEnvelopeGap_eq_buffer j.hab j.huv j.hAge j.L.coe_nonneg time
      (Ioo_subset_Icc_self hx') (j.spaceLip z.1 time)
  have derivEq : Dx z=U z.1 z.2-p z.1 z.2 := d0.deriv
  rw [derivEq] at Eq ⊢
  linear_combination Eq

end KS.Stability
