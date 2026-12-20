import KS.Stability.JointWalls.ShortRiseChain
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- A sharp rise forces an entire closed interval of large positive
slope inside the same two sample points, including samples near a wall. -/
theorem joint_wall_short_rise_core (U : ℝ→ℝ) {x y B L δ η M N : ℝ}
    (xy : x≤y) (width : y-x≤L) (bp : 0≤B) (up : B<U y-U x)
    (df : Differentiable ℝ U) (cap : ∀ s∈Icc x y,deriv U s≤M)
    (lip : ∀ s∈Icc x y,∀ t∈Icc x y,|deriv U s-deriv U t|≤N*|s-t|)
    (ep : 0≤η) (dp : 0≤δ) (np : 0≤N) (mp : 0<M)
    (pay : η*L≤B) (room : M*(2*δ)≤B) (regular : N*δ≤η/2) :
    ∃ a : ℝ,x≤a ∧ a+δ≤y ∧ ∀ z∈Icc a (a+δ),η/2≤deriv U z := by
  have lt : x<y := lt_of_le_of_ne xy (fun e=>by subst y;linarith only [bp,up])
  obtain ⟨s,hs,eqn⟩:=exists_deriv_eq_slope U lt df.continuous.continuousOn df.differentiableOn
  have prod := (eq_div_iff (sub_ne_zero.mpr lt.ne')).mp eqn
  have hs' : s∈Icc x y:=⟨hs.1.le,hs.2.le⟩
  have height : η<deriv U s:=by
    apply lt_of_mul_lt_mul_right (a:=y-x)
    · calc η*(y-x)≤η*L:=mul_le_mul_of_nonneg_left width ep
           _≤B:=pay
           _<deriv U s*(y-x):=by linarith only [up,prod]
    · exact sub_nonneg.mpr xy
  have wide : 2*δ≤y-x:=by
    apply le_of_mul_le_mul_left (a:=M) _ mp
    calc M*(2*δ)≤B:=room
         _≤deriv U s*(y-x):=by linarith only [up,prod]
         _≤M*(y-x):=mul_le_mul_of_nonneg_right (cap s hs') (sub_nonneg.mpr xy)
  have close (z : ℝ) (hz : z∈Icc x y) (near : |z-s|≤δ) : η/2≤deriv U z:=by
    have e:=(lip z hz s hs').trans (mul_le_mul_of_nonneg_left near np)
    linarith only [(abs_le.mp e).1,regular,height]
  by_cases left : x≤s-δ
  · refine ⟨s-δ,left,by linarith only [hs.2],?_⟩
    intro z hz
    exact close z ⟨left.trans hz.1,by linarith only [hz.2,hs.2]⟩
      (abs_le.mpr ⟨by linarith only [hz.1],by linarith only [hz.2,dp]⟩)
  · have right : s+δ≤y:=by linarith only [lt_of_not_ge left,wide]
    refine ⟨s,hs.1.le,right,?_⟩
    intro z hz
    exact close z ⟨hs.1.le.trans hz.1,hz.2.trans right⟩
      (abs_le.mpr ⟨by linarith only [hz.1,dp],by linarith only [hz.2]⟩)
end KS.Stability