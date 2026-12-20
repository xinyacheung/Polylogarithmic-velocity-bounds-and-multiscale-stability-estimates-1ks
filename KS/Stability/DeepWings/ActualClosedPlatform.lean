import KS.Stability.DeepWings.ActualWingVarianceIntegrable
import KS.Stability.Reverse.JointLocalEnvelopeDerivative

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- Select one measurable platform for all interior prefixes and the
last closed time face. The chosen value is the actual slope of the
finite envelope at the same moving anchor. -/
theorem PhysicalFiniteHeightLayer.wing_actual_closed_platform {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) {a b c d : ℝ} (ap : 0<j.a)
    (lo : j.a≤a) (hi : b≤j.b) (Jp : 0<j.L)
    (room : Icc c d⊆Ioo (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ)))
    (anchor : ℝ→ℝ) (am : Measurable anchor) (anc : ∀ t∈Icc a b,anchor t∈Icc c d) :
    let H := physicalKSGalileanHeight φ hφ j.speed j.epoch
    let p := fun t=>deriv (twoFootEnvelopeIn (H t) j.age j.u j.v)
    ∃ m : ℝ→ℝ, Measurable m ∧ ∀ t∈Icc a b,m t=p t (anchor t) ∧ |m t|≤j.L := by
  intro H p
  let box := Icc a b ×ˢ Icc c d
  let U := physicalKSGalileanVelocity φ hφ j.speed j.epoch
  let R := j.bareObservation j.speed j.epoch
  let Dx := fun z : ℝ×ℝ=>deriv (R z.1) z.2
  have B : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have sub : box⊆Icc j.a j.b ×ˢ (univ : Set ℝ) :=
    fun z hz=>⟨⟨lo.trans hz.1.1,hz.1.2.trans hi⟩,mem_univ _⟩
  have db : BoundedMeasurableOnRect box Dx := j.observedGapSlope_bounded j.speed j.epoch box
  have ub : BoundedMeasurableOnRect box (Function.uncurry U) :=
    BoundedMeasurableOnRect.of_continuousOn_compact B ((j.ownVelocity_continuousOn ap).mono sub)
  let f := finiteClippedEnvelopeGap H j.hab j.huv j.age
  have owned (t x : ℝ) : R t x=f (t,x) := by
    change f (t,x+j.speed*(t-j.epoch)-j.speed*(t-j.epoch))=_
    rw [add_sub_cancel_right]
  have laws (t : ℝ) (ht : t∈Icc a b) (x : ℝ) (hx : x∈Icc c d) :
      U t x-Dx (t,x)=p t x ∧ |p t x|≤j.L := by
    have pt := ap.trans_le (lo.trans ht.1)
    have hT : t∈Icc j.a j.b := ⟨lo.trans ht.1,ht.2.trans hi⟩
    obtain ⟨K,kp⟩ := physicalKSHeightSlope_lipschitz φ hφ pt
    let o := j.speed*(t-j.epoch)
    have sl (a : ℝ) (_ : a∈Ioo j.u j.v) (b : ℝ) (_ : b∈Ioo j.u j.v) :
        |U t a-U t b|≤(K:ℝ)*|a-b| := by
      have P := kp.dist_le_mul (a+o) (b+o)
      simp only [Real.dist_eq,add_sub_add_right_eq_sub] at P
      change |physicalKSHeightSlope φ hφ t (a+o)-j.speed-
        (physicalKSHeightSlope φ hφ t (b+o)-j.speed)|≤_
      rw [sub_sub_sub_cancel_right]
      exact P
    have q := reverse_joint_local_envelope_derivative (H t) (U t) j.huv j.hAge Jp
      (j.spaceLip t hT)
      (fun x _=>hasDerivAt_physicalKSGalileanHeight_space φ hφ j.speed j.epoch t x pt)
      sl (room hx)
    have D : HasDerivAt (R t) (U t x-p t x) x := by
      apply q.1.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds (room hx).1 (room hx).2] with y hy
      rw [owned]
      exact finiteClippedEnvelopeGap_eq_buffer j.hab j.huv j.hAge j.L.coe_nonneg hT
        (Ioo_subset_Icc_self hy) (j.spaceLip t hT)
    have hd := D.deriv
    change Dx (t,x)=U t x-p t x at hd
    refine ⟨by linarith only [hd],?_⟩
    have P := q.2.2.1
    change |x+j.age*p t x-x|≤j.age*(j.L:ℝ) at P
    rw [add_sub_cancel_left,abs_mul,abs_of_pos j.hAge] at P
    exact le_of_mul_le_mul_left P j.hAge
  have pb : BoundedMeasurableOnRect box (Function.uncurry p) :=
    (ub.sub db).congr (by intro ⟨t,x⟩ hx; exact (laws t hx.1 x hx.2).1)
  obtain ⟨P,PM,PE,_,_,_⟩:=pb
  refine ⟨fun t=>P (t,anchor t),PM.comp (measurable_id.prodMk am),?_⟩
  intro t ht
  have eq := PE (show (t,anchor t)∈box from ⟨ht,anc t ht⟩)
  refine ⟨eq,?_⟩
  change |P (t,anchor t)|≤j.L
  rw [eq]
  exact (laws t ht (anchor t) (anc t ht)).2

end KS.Stability
