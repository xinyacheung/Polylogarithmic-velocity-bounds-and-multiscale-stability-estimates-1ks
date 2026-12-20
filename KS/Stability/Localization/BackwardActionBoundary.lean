import KS.Stability.Localization.BackwardActionTruncation
open Set
namespace KS.Stability
/-- A value below every parabolic boundary cost produces a strict
interior lower contact on a compactly contained time slice. -/
theorem local_backward_action_boundary (F : ℝ × ℝ → ℝ) (A t l h x H : ℝ)
    (At' : A<t) (xin : x∈Icc l h)
    (fc : ContinuousOn F (Icc A t ×ˢ Icc l h)) (gap : F (t,x)<H)
    (bound : ∀ z∈Icc A t ×ˢ Icc l h,z.1<t → z.1=A ∨ z.2=l ∨ z.2=h →
        H≤F z+(z.2-x)^2/(2*(t-z.1))) :
    ∃ T ε : ℝ,T<t ∧ 0<ε ∧ ∃ z∈Ioo A T ×ˢ Ioo l h,∃ K : ℝ,
      let ψ := fun a b : ℝ => K-((b-x)^2/2+ε)/(t-a)
      (∀ w∈Icc A T ×ˢ Icc l h,ψ w.1 w.2≤F w) ∧ ψ z.1 z.2=F z ∧
      ∃ V P : ℝ,HasDerivAt (fun a => ψ a z.2) V z.1 ∧ HasDerivAt (ψ z.1) P z.2 ∧ V+P^2/2<0 := by
  let S := Icc A t ×ˢ Icc l h
  have ht : (t,x)∈S := ⟨⟨At'.le,le_rfl⟩,xin⟩
  have cont := (Metric.continuousWithinAt_iff.mp (fc (t,x) ht)) (H-F (t,x)) (sub_pos.mpr gap)
  obtain ⟨δ,dp,D⟩ := cont
  let d := min (δ/2) ((t-A)/2)
  have pd : 0<d := lt_min (by linarith) (by linarith)
  have dD : d<δ := (min_le_left _ _).trans_lt (by linarith)
  have dA : d≤(t-A)/2 := min_le_right _ _
  let s := t-d
  have As : A≤s := by dsimp [s]; linarith
  have st : s<t := by dsimp [s]; linarith
  have sz : (s,x)∈S := ⟨⟨As,st.le⟩,xin⟩
  have near : dist (s,x) (t,x)<δ := by
    rw [Prod.dist_eq,dist_self, max_eq_left dist_nonneg,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr st.le)]
    dsimp [s]; linarith
  have close := D sz near
  rw [Real.dist_eq] at close
  have cheap : F (s,x)<H := by linarith only [(le_abs_self _).trans_lt close]
  obtain ⟨m,hm⟩ := (isCompact_Icc.prod isCompact_Icc).bddBelow_image fc
  obtain ⟨T,ε,sT,Tt,ep,low,wall⟩ := local_action_truncation F A t l h x s H m As st xin cheap
    (fun z hz => hm ⟨z,hz,rfl⟩) bound
  refine ⟨T,ε,Tt,ep,?_⟩
  exact local_backward_barrier_minimum F A T l h t x ε H Tt ep
    (fc.mono (prod_mono (Icc_subset_Icc le_rfl Tt.le) Subset.rfl))
    ⟨(s,x),⟨⟨As,sT.le⟩,xin⟩,low⟩ wall
end KS.Stability