import KS.Stability.Reverse.JointLocalMarkerClosedFeet
open Set
namespace KS.Stability

/-- At every finite receiver the two extremal velocities are actually
attained by minimizing feet in the same compact birth interval. -/
theorem reverse_joint_local_marker_extrema (H : ℝ→ℝ) {a b h x : ℝ}
    (ab : a≤b) (hc : ContinuousOn H (Icc a b)) :
    let A := shallowForesightAction H h x
    ∃ l∈Icc a b,∃ u∈Icc a b, (∀ z∈Icc a b,A l≤A z) ∧ (∀ z∈Icc a b,A u≤A z) ∧
      ∀ f∈Icc a b,(∀ z∈Icc a b,A f≤A z) → (x-f)/h∈Icc ((x-l)/h) ((x-u)/h) := by
  intro A
  have ct : ContinuousOn A (Icc a b) := hc.add (((continuous_const.sub continuous_id).pow 2).div_const _).continuousOn
  obtain ⟨q,hq,best⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ab) ct
  let S := {z∈Icc a b | A z ≤ A q}
  have closed : IsClosed S := isClosed_Icc.isClosed_le ct continuousOn_const
  have comp : IsCompact S := isCompact_Icc.of_isClosed_subset closed (fun _ hz => hz.1)
  have non : S.Nonempty := ⟨q,hq,le_rfl⟩
  let v := fun f : ℝ => (x-f)/h
  have cv : ContinuousOn v S := ((continuous_const.sub continuous_id).div_const _).continuousOn
  obtain ⟨l,hl,lm⟩ := comp.exists_isMinOn non cv
  obtain ⟨u,hu,um⟩ := comp.exists_isMaxOn non cv
  refine ⟨l,hl.1,u,hu.1,fun z hz => hl.2.trans (best hz),fun z hz => hu.2.trans (best hz),?_⟩
  intro f hf fm
  have sf : f∈S := ⟨hf,fm q hq⟩
  exact ⟨lm sf,um sf⟩

/-- Every a.e. derivative between the two extremal true velocities is a
two-foot speed with a physical convex coefficient, including coalescence. -/
theorem reverse_joint_marker_speed_blend {l u p : ℝ} (ok : p∈Icc l u) :
    ∃ θ∈Icc (0:ℝ) 1,p=θ*l+(1-θ)*u := by
  rcases eq_or_lt_of_le (ok.1.trans ok.2) with e|e
  · exact ⟨1,⟨zero_le_one,le_rfl⟩,by simp; linarith [ok.1,ok.2]⟩
  let θ := (u-p)/(u-l)
  have d := sub_pos.mpr e
  have θ0 : 0≤θ := div_nonneg (sub_nonneg.mpr ok.2) d.le
  have θ1 : θ≤1 := (div_le_one d).2 (by linarith [ok.1])
  exact ⟨θ,⟨θ0,θ1⟩,by have H : θ*(u-l)=u-p := div_mul_cancel₀ _ d.ne'; nlinarith only [H]⟩

end KS.Stability
