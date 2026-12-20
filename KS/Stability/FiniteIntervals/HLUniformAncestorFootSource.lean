import KS.Stability.FiniteIntervals.HLAdaptiveTree
import KS.Stability.FiniteIntervals.HLContactFootStop
import KS.Stability.FiniteIntervals.HLActualFootSupportData
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Uniform in the amplitude, location, Galilean frame and generation.
Each actual measurable ancestor foot is followed at its own fixed
terminal site to a uniformly bounded protected physical past. -/
theorem finite_HL_receiver_foot_past {κ D : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤D) (budget : 4+κ<D*(κ/2000)) :
    ∃ m : ℝ,1<m ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {V α : ℝ}
    (p : HLProtectedReceiver φ hφ V D α), 1≤V →
    ∀ t∈Icc p.start p.finish,∀ x, |x-p.center t|≤3*p.width →
    let j:=p.layer
    let z:=x-j.speed*(t-j.epoch)
    ∀ y∈({j.finiteLeft t z,j.finiteRight t z}:Set ℝ),
      ∃ (w B : ℝ),B≤m ∧ ProtectedActualFootPast φ hφ w t (y+j.speed*(t-j.epoch)) B := by
  obtain ⟨m,hm,stop⟩ := finite_HL_contact_foot_stop hk hk₁ D1 budget
  obtain ⟨cut,first⟩ := Filter.eventually_atTop.1 (finite_HL_foot_restart hk hk₁ D1 budget)
  refine ⟨max m cut,hm.trans_le (le_max_left ..),?_⟩
  intro φ hφ V α p V1 t ht x hx j z y hy
  let r:=V^(-(1/3:ℝ))
  have vp:=zero_lt_one.trans_le V1
  obtain ⟨pos,early,latest,inner,cap⟩ := p.room t ht x hx
  have hp:=j.hAge
  have rad : 0≤4*r^4 := by positivity
  have tpos : 0<t := by linarith only [pos,rad,hp]
  have tj : t∈Icc j.a j.b := ⟨by linarith only [early,hp,rad],latest⟩
  obtain ⟨dist,inside,contact,supp⟩ := finite_HL_actual_foot_support_data j tpos tj vp p.amplitude inner y hy
  by_cases large : cut≤V
  · obtain ⟨_,v1,short,side,one⟩ := first V large
    have old := finite_HL_foot_support_from_frame φ hφ j.speed j.epoch t y j.u j.v j.age (4*j.age*V)
      ⟨inside.1.le,inside.2.le⟩ supp
    have age : j.age=V^D := p.age
    rw [age] at pos inside cap contact old
    obtain ⟨q,_,box⟩ := one φ hφ j.speed j.epoch t j.u j.v y pos inside cap contact
    have old' := finite_HL_foot_support_shrink old (Real.rpow_pos_of_pos (zero_lt_one.trans_le v1) D) short side
    obtain ⟨w,B,low,past⟩ := stop φ hφ t _ (j.speed+q) _ v1 box old'
    exact ⟨w,B,low.trans (le_max_left ..),past⟩
  · have width : 0≤p.width := by linarith only [abs_nonneg (x-p.center t),hx]
    have diff : y+j.speed*(t-j.epoch)-p.center t=(y-z)+(x-p.center t) := by dsimp only [z];ring
    have near : |y+j.speed*(t-j.epoch)-p.center t|≤4*p.width+4*(V^D)*V := by
      rw [diff]
      apply (abs_add_le ..).trans
      rw [show j.age=V^D from p.age] at dist
      linarith only [dist,hx,width]
    exact ⟨j.speed,V,(lt_of_not_ge large).le.trans (le_max_right ..),p.foot t ht _ near⟩

/-- Both actual KS linear sources on all protected ancestry levels have
one absolute bound, including feet far outside the final small child. -/
theorem finite_HL_uniform_ancestor_foot_source {κ D : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤D) (budget : 4+κ<D*(κ/2000)) :
    ∃ E : ℝ,0≤E ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {V α : ℝ}
    (p : HLProtectedReceiver φ hφ V D α), 1≤V →
    ∀ t∈Icc p.start p.finish,∀ x, |x-p.center t|≤3*p.width →
    let j:=p.layer
    let z:=x-j.speed*(t-j.epoch)
    ∀ y∈({j.finiteLeft t z,j.finiteRight t z}:Set ℝ),
      |physicalKSHeightLinearTerm φ hφ t (y+j.speed*(t-j.epoch))|≤E := by
  obtain ⟨m,hm,foot⟩ := finite_HL_receiver_foot_past hk hk₁ D1 budget
  obtain ⟨C,C1,fee⟩ := physicalKS_protected_foot_linear_error
  have cpos:=zero_le_one.trans C1
  refine ⟨C*m^2,mul_nonneg cpos (sq_nonneg _),?_⟩
  intro φ hφ V α p V1 t ht x hx j z y hy
  obtain ⟨w,B,hB,past⟩ := foot p V1 t ht x hx y hy
  have h := fee φ hφ t _ _ w w B 0 past past le_rfl zero_le_one
  simp only [sub_zero,one_mul,zero_mul,add_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans past.1) hB 2) cpos)
end KS.Stability
