import KS.Stability.FiniteIntervals.HLAdaptiveTree
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Current physical jets and the full buffer are furnished by the same
protected receiver at each point, including both walls and both times. -/
theorem finite_HL_receiver_point_data {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {V D α : ℝ}
    (p : HLProtectedReceiver φ hφ V D α) (hV : 1≤V) {t x : ℝ}
    (ht : t∈Icc p.start p.finish) (hx : |x-p.center t|≤3*p.width) :
    let j:=p.layer
    t∈Icc j.a j.b ∧ x-j.speed*(t-j.epoch)∈Ioo (j.u+8*j.age*(j.L:ℝ)) (j.v-8*j.age*(j.L:ℝ)) ∧
    ProtectedActualFootPast φ hφ j.speed t x V ∧ |physicalKSHeightSlope φ hφ t x-j.speed|≤V := by
  intro j
  obtain ⟨_,old,upto,core,_⟩ := p.room t ht x hx
  let r:=V^(-(1/3:ℝ))
  have age:=j.hAge
  have rad : 0≤4*r^4 := by positivity
  have vp:=zero_lt_one.trans_le hV
  have wid : 0≤p.width := by linarith only [hx,abs_nonneg (x-p.center t)]
  have rad2 : 0≤4*V^D*V := by positivity
  have past := p.foot t ht x (by linarith only [hx,wid,rad2])
  refine ⟨⟨by linarith only [old,age,rad],upto⟩,by simpa only [j,p.amplitude] using core,past,?_⟩
  have H := past.2.2 0 (by constructor <;> norm_num) 0 (by constructor <;> norm_num)
  simpa only [mul_zero,add_zero] using H
end KS.Stability
