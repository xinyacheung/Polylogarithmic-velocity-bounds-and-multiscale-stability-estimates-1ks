import KS.Stability.PhysicalSpace.ActualFiniteMaterialAbsorption
import KS.Stability.PhysicalSpace.ActualMovingStrongJets
import KS.Stability.FiniteIntervals.GapProductTimeDifferentiable
import KS.Stability.FiniteIntervals.GapBufferedJointSlope
import KS.Stability.Estimates.MovingObservationChainLocal
import KS.Stability.Estimates.GalileanHeightRectangleBounds

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators Topology

namespace KS.Stability

/-- Each inherited material equation keeps the same physical receiver
in a new constant-speed frame. Both true feet stay in the ancestor's
own box. The two velocities differ by exactly the speed of the shear. -/
theorem PhysicalFiniteHeightLayer.observe_material_ae
    {φ : H1} {hφ} (j : PhysicalFiniteHeightLayer φ hφ)
    (p s₀ c d K : ℝ) (ha : 0 < j.a) (hL : 0 < j.L) (hK : 0 ≤ K)
    (hInner : Ioo c d ⊆ Ioo (j.u+4*j.age*(j.L : ℝ)) (j.v-4*j.age*(j.L : ℝ)))
    (hBuf : ∀ x ∈ Ioo c d, ∀ y, |y-x| ≤ 4*j.age*(j.L : ℝ) →
      y ∈ Icc (j.u+4*j.age*(j.L : ℝ)) (j.v-4*j.age*(j.L : ℝ)))
    (hSlope : ∀ t ∈ Ioo j.a j.b, ∀ y ∈ Ioo j.u j.v, ∀ z ∈ Ioo j.u j.v,
      |physicalKSGalileanVelocity φ hφ j.speed j.epoch t y-
        physicalKSGalileanVelocity φ hφ j.speed j.epoch t z| ≤ K*|y-z|)
    (hU : Measurable (Function.uncurry (physicalKSGalileanVelocity φ hφ j.speed j.epoch)))
    (he : Measurable (fun z : ℝ × ℝ =>
      physicalKSHeightLinearTerm φ hφ z.1 (z.2+j.speed*(z.1-j.epoch)))) :
    let H := physicalKSGalileanHeight φ hφ j.speed j.epoch
    let f := finiteClippedEnvelopeGap H j.hab j.huv j.age
    let e := fun t y => physicalKSHeightLinearTerm φ hφ t (y+j.speed*(t-j.epoch))
    let S := fun z : ℝ × ℝ => (z.1,z.2+p*(z.1-s₀)-j.speed*(z.1-j.epoch))
    let l := fun z : ℝ × ℝ => z.2-gapRayLength f (-1) z
    let r := fun z : ℝ × ℝ => z.2+gapRayLength f 1 z
    let w := fun z : ℝ × ℝ => (z.2-l z)/(r z-l z)
    let e_c := fun z : ℝ × ℝ => (1-w z)*e z.1 (l z)+w z*e z.1 (r z)
    ∀ᵐ z ∂((volume : Measure ℝ).prod volume), S z ∈ Ioo j.a j.b ×ˢ Ioo c d →
      deriv (j.observe p s₀ z.2) z.1+
        physicalKSGalileanVelocity φ hφ p s₀ z.1 z.2*
          deriv (fun x => j.observe p s₀ x z.1) z.2 =
        j.θ/2*(e z.1 (S z).2-e_c (S z)+j.observedGeometry p s₀ z.1 z.2+
          (deriv (j.bareObservation p s₀ z.1) z.2)^2/2) := by
  dsimp only
  let H := physicalKSGalileanHeight φ hφ j.speed j.epoch
  let U := physicalKSGalileanVelocity φ hφ j.speed j.epoch
  let e := fun t y => physicalKSHeightLinearTerm φ hφ t (y+j.speed*(t-j.epoch))
  let f := finiteClippedEnvelopeGap H j.hab j.huv j.age
  let S := fun z : ℝ × ℝ => (z.1,z.2+p*(z.1-s₀)-j.speed*(z.1-j.epoch))
  have hsMP : MeasurePreserving S ((volume : Measure ℝ).prod volume) (volume.prod volume) := by
    have H := (physicalMovingFrame_measurePreserving (volume : Measure ℝ) (-j.speed) j.epoch).comp
      (physicalMovingFrame_measurePreserving (volume : Measure ℝ) p s₀)
    convert H using 1
    funext z
    simp only [S,Function.comp_apply,neg_mul,sub_eq_add_neg]
  have hX (t : ℝ) (ht : t ∈ Ioo j.a j.b) (y : ℝ) (_ : y ∈ Ioo j.u j.v) :
      HasDerivAt (H t) (U t y) y :=
    hasDerivAt_physicalKSGalileanHeight_space φ hφ j.speed j.epoch t y (ha.trans ht.1)
  have hH (t : ℝ) (ht : t ∈ Ioo j.a j.b) (y : ℝ) (_ : y ∈ Ioo j.u j.v) :
      HasDerivAt (fun τ => H τ y) (e t y-(U t y)^2/2) t :=
    hasDerivAt_physicalKSGalileanHeight_time φ hφ j.speed j.epoch (ha.trans ht.1) y
  have hMat := finiteTwoFoot_ae_prod_material_including_contact j.hab j.huv j.hAge hL
    hInner hBuf j.spaceLip j.timeLip hH hX hU he
  have hTm := finiteClippedEnvelopeGap_ae_prod_time_differentiable j.hab j.huv j.hAge j.timeLip j.spaceLip
  filter_upwards [hsMP.quasiMeasurePreserving.ae hMat,hsMP.quasiMeasurePreserving.ae hTm]
    with z hMat' hTm' hz
  let t := z.1
  let x := z.2
  let y := (S z).2
  let dₓ := deriv (fun a => f (t,a)) y
  let dₜ := deriv (fun a => f (a,y)) t
  have hy := hInner hz.2
  obtain ⟨hF,hC⟩ := finiteClippedEnvelopeGap_buffered_joint_slope j.hab j.huv j.hAge hK
    (t := t) (x := y) hz.1 hy j.spaceLip j.timeLip hX hSlope
  have hC' : ContinuousAt (fun z : ℝ × ℝ => deriv (fun v => f (z.1,v)) z.2) (t,y) := hC
  have hDₜ := hasDerivAt_straight_moving_observation_on_buffer
    (p := p-j.speed) hz.1 hy hTm'.hasDerivAt hF hC'
  have hDₜ' : HasDerivAt (j.observe p s₀ x) (j.θ/2*(dₜ+(p-j.speed)*dₓ)) t := by
    convert hDₜ.const_mul (j.θ/2) using 1
    funext τ
    unfold PhysicalFiniteHeightLayer.observe
    change j.θ/2*f (τ,x+p*(τ-s₀)-j.speed*(τ-j.epoch)) =
      j.θ/2*f (τ,y+(p-j.speed)*(τ-t))
    simp only [y,S,t,x]
    congr 2
    ring
  have hDₓ : HasDerivAt (j.bareObservation p s₀ t) dₓ x := by
    let v := fun q : ℝ => q+p*(t-s₀)-j.speed*(t-j.epoch)
    have hv : HasDerivAt v 1 x :=
      (((hasDerivAt_id x).add_const (p*(t-s₀))).sub_const (j.speed*(t-j.epoch)))
    have hh := (hF t hz.1 y hy).comp x hv
    change HasDerivAt ((fun y => f (t,y)) ∘ v) dₓ x
    simpa only [mul_one] using hh
  have hDₓ' : deriv (fun v => j.observe p s₀ v t) x = j.θ/2*dₓ :=
    (hDₓ.const_mul _).deriv
  have hVel : physicalKSGalileanVelocity φ hφ p s₀ t x+(p-j.speed)=U t y := by
    unfold U physicalKSGalileanVelocity
    dsimp only [y,S,t,x]
    rw [show z.2+p*(z.1-s₀)-j.speed*(z.1-j.epoch)+j.speed*(z.1-j.epoch) =
      z.2+p*(z.1-s₀) by ring]
    ring
  rw [hDₜ'.deriv,hDₓ',hDₓ.deriv]
  have hLaw := hMat' hz
  have hG : j.observedGeometry p s₀ t x = finiteClippedEnvelopeGeometry H j.hab j.huv j.age (t,y) := rfl
  rw [hG]
  calc
    _ = j.θ/2*(dₜ+(physicalKSGalileanVelocity φ hφ p s₀ t x+(p-j.speed))*dₓ) := by ring
    _ = _ := by
      rw [hVel]
      congr 1


end KS.Stability
