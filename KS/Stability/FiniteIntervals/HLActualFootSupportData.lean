import KS.Stability.FiniteIntervals.HLMeasurableFeetContact
import KS.Stability.FiniteIntervals.ActualProtectedFootConsumer
import KS.Stability.FiniteIntervals.EnvelopeSupportingSlope
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Both actual measurable feet have enough remaining one-sided room
and zero restricted-envelope deficit at the same time. -/
theorem finite_HL_actual_foot_support_data {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) {t z V : ℝ} (tpos : 0<t) (ht : t∈Icc j.a j.b)
    (vp : 0<V) (amp : (j.L:ℝ)=V) (hz : z∈Ioo (j.u+8*j.age*V) (j.v-8*j.age*V)) :
    let F:=physicalKSGalileanHeight φ hφ j.speed j.epoch t
    ∀ y∈({j.finiteLeft t z,j.finiteRight t z}:Set ℝ),
      |y-z|≤4*j.age*V ∧ y∈Ioo (j.u+4*j.age*V) (j.v-4*j.age*V) ∧
      F y≤twoFootEnvelopeIn F j.age j.u j.v y ∧
      ∃ q : ℝ,∀ s∈Icc j.u j.v,F y+q*(s-y)-(s-y)^2/(2*j.age)≤F s := by
  intro F y hy
  let G:=fun s => F (projIcc j.u j.v j.huv s)
  obtain ⟨hl,hr⟩ := finiteClippedEnvelopeFeet_bounds (x:=z) j.hab j.huv j.hAge j.L.coe_nonneg ht j.spaceLip
  obtain ⟨lc,rc⟩ := finite_HL_measurable_feet_contact (x:=z) j.hab j.huv j.hAge j.L.coe_nonneg ht j.spaceLip
  change j.finiteLeft t z∈Icc (z-4*j.age*(j.L:ℝ)) z at hl
  change j.finiteRight t z∈Icc z (z+4*j.age*(j.L:ℝ)) at hr
  rw [amp] at hl hr
  change twoFootEnvelope G j.age (j.finiteLeft t z)=G _ at lc
  change twoFootEnvelope G j.age (j.finiteRight t z)=G _ at rc
  have pos : 0<4*j.age*V := by have a:=j.hAge;positivity
  have both : |y-z|≤4*j.age*V ∧ twoFootEnvelope G j.age y=G y := by
    rcases Set.mem_insert_iff.mp hy with left|right
    · subst y
      exact ⟨abs_le.mpr ⟨by linarith only [hl.1],by linarith only [hl.2,pos]⟩,lc⟩
    · have eqn := Set.mem_singleton_iff.mp right
      subst y
      exact ⟨abs_le.mpr ⟨by linarith only [hr.1,pos],by linarith only [hr.2]⟩,rc⟩
  have dx:=abs_le.mp both.1
  have inner : y∈Ioo (j.u+4*j.age*V) (j.v-4*j.age*V) := by
    exact ⟨by linarith only [dx.1,hz.1],by linarith only [dx.2,hz.2]⟩
  have hyI : y∈Icc j.u j.v := ⟨by linarith only [inner.1,pos],by linarith only [inner.2,pos]⟩
  have lip:=j.spaceLip t ht
  rw [amp] at lip
  have same := twoFootEnvelopeIn_eq_clipped_of_buffer j.hAge j.huv vp.le lip ⟨inner.1.le,inner.2.le⟩
  change twoFootEnvelopeIn F j.age j.u j.v y=twoFootEnvelope G j.age y at same
  have touch : twoFootEnvelopeIn F j.age j.u j.v y=F y :=
    same.trans (both.2.trans (by simp only [G,projIcc_of_mem j.huv hyI]))
  obtain ⟨q,_,support⟩ := twoFootEnvelopeIn_has_supporting_parabola j.huv j.hAge vp lip ⟨inner.1.le,inner.2.le⟩
    (hasDerivAt_physicalKSGalileanHeight_space φ hφ j.speed j.epoch t y tpos)
  rw [touch] at support
  exact ⟨both.1,inner,touch.symm.le,q,support⟩
end KS.Stability
