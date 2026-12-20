import KS.Stability.DeepWings.FiniteRectangle
import KS.Stability.PhysicalSpace.ActualFiniteFootError
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- All four background fields of the finite wing balance are genuine
bounded measurable physical fields on the receiving rectangle. These
qualitative bounds do not supply the quantitative wing cost. -/
theorem PhysicalFiniteHeightLayer.wing_rectangle_fields {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) {a b c d : ℝ} (ap : 0<j.a)
    (lo : j.a<a) (hi : b<j.b)
    (room : Icc c d⊆Ioo (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ)))
    (K : ℝ) (slope : ∀ t∈Ioo j.a j.b,∀ x∈Ioo j.u j.v,∀ y∈Ioo j.u j.v,
      |physicalKSGalileanVelocity φ hφ j.speed j.epoch t x-
        physicalKSGalileanVelocity φ hφ j.speed j.epoch t y|≤K*|x-y|) :
    let H := physicalKSGalileanHeight φ hφ j.speed j.epoch
    let f := finiteClippedEnvelopeGap H j.hab j.huv j.age
    let p := fun t => deriv (twoFootEnvelopeIn (H t) j.age j.u j.v)
    let e := fun t x => physicalKSHeightLinearTerm φ hφ t (x+j.speed*(t-j.epoch))
    let l := fun z : ℝ × ℝ => z.2-gapRayLength f (-1) z
    let r := fun z : ℝ × ℝ => z.2+gapRayLength f 1 z
    let w := fun z : ℝ × ℝ => (z.2-l z)/(r z-l z)
    let e_c := fun z : ℝ × ℝ => (1-w z)*e z.1 (l z)+w z*e z.1 (r z)
    let J := fun z : ℝ × ℝ => e z.1 z.2-e_c z+finiteClippedEnvelopeGeometry H j.hab j.huv j.age z
    let Dₓ := fun t x => deriv (fun y => f (t,y)) x
    let box := Icc a b ×ˢ Icc c d
    BoundedMeasurableOnRect box f ∧ BoundedMeasurableOnRect box J ∧
      BoundedMeasurableOnRect box (Function.uncurry p) ∧ BoundedMeasurableOnRect box (Function.uncurry Dₓ) := by
  intro H f p e l r w ec J Dx box
  let U := physicalKSGalileanVelocity φ hφ j.speed j.epoch
  have B : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have tt (z : ℝ × ℝ) (hz : z∈box) : z.1∈Ioo j.a j.b :=
    ⟨lo.trans_le hz.1.1,hz.1.2.trans_lt hi⟩
  have sub : box⊆Icc j.a j.b ×ˢ Icc c d := fun z hz => ⟨Ioo_subset_Icc_self (tt z hz),hz.2⟩
  have narrow {A : ℝ × ℝ → ℝ} (bA : BoundedMeasurableOnRect (Icc j.a j.b ×ˢ Icc c d) A) :
      BoundedMeasurableOnRect box A := by
    obtain ⟨f,hf,eq,C,cp,cap⟩ := bA
    exact ⟨f,hf,fun z hz => eq (sub hz),C,cp,fun z hz => cap z (sub hz)⟩
  have owned (t x : ℝ) : j.bareObservation j.speed j.epoch t x=f (t,x) := by
    unfold PhysicalFiniteHeightLayer.bareObservation
    change f (t,x+j.speed*(t-j.epoch)-j.speed*(t-j.epoch))=_
    rw [add_sub_cancel_right]
  have contGap : Continuous f :=
    (finiteClippedEnvelopeRays_measurable H j.hab j.huv j.hAge j.timeLip j.spaceLip).1
  have dg : BoundedMeasurableOnRect box (Function.uncurry Dx) :=
    (j.observedGapSlope_bounded j.speed j.epoch box).congr (by
      intro z _
      change deriv (j.bareObservation j.speed j.epoch z.1) z.2=deriv (fun x => f (z.1,x)) z.2
      rw [funext (owned z.1)])
  have geometry : BoundedMeasurableOnRect box (finiteClippedEnvelopeGeometry H j.hab j.huv j.age) :=
    (j.observedGeometry_bounded j.speed j.epoch (fun z hz => Ioo_subset_Icc_self (tt z hz))).congr
      (by intro z _; unfold PhysicalFiniteHeightLayer.observedGeometry
          change finiteClippedEnvelopeGeometry H j.hab j.huv j.age
            (z.1,z.2+j.speed*(z.1-j.epoch)-j.speed*(z.1-j.epoch))=_
          rw [add_sub_cancel_right])
  have jp : BoundedMeasurableOnRect box J :=
    ((narrow (j.ownLinearError_bounded_on_rect c d ap)).sub
      (narrow (j.ownFootError_bounded_on_rect c d ap (room.trans Ioo_subset_Icc_self)))).add geometry
  have hU : BoundedMeasurableOnRect box (Function.uncurry U) :=
    BoundedMeasurableOnRect.of_continuousOn_compact B ((j.ownVelocity_continuousOn ap).mono
      (fun z hz => ⟨(sub hz).1,mem_univ _⟩))
  have rel (z : ℝ × ℝ) (hz : z∈box) : U z.1 z.2-Dx z.1 z.2=p z.1 z.2 := by
    have hX (x : ℝ) (_ : x∈Ioo j.u j.v) := hasDerivAt_physicalKSGalileanHeight_space φ hφ
      j.speed j.epoch z.1 x (ap.trans (tt z hz).1)
    have H := (finiteTwoFoot_wing_transport j.huv j.hAge j.L.coe_nonneg (j.spaceLip z.1 (sub hz).1)
      hX (slope z.1 (tt z hz)) z.2 (room hz.2)).2.1
    have C : HasDerivAt (fun x => f (z.1,x)) (U z.1 z.2-p z.1 z.2) z.2 := by
      apply H.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds (room hz.2).1 (room hz.2).2] with x hx
      exact finiteClippedEnvelopeGap_eq_buffer j.hab j.huv j.hAge j.L.coe_nonneg (sub hz).1
        (Ioo_subset_Icc_self hx) (j.spaceLip z.1 (sub hz).1)
    have e := C.deriv
    change Dx z.1 z.2=U z.1 z.2-p z.1 z.2 at e
    linarith only [e]
  exact ⟨BoundedMeasurableOnRect.continuousOn B contGap,jp,(hU.sub dg).congr rel,dg⟩

end KS.Stability
