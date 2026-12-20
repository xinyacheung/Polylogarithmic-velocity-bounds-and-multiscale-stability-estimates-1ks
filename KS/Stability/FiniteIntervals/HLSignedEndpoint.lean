import KS.Stability.Estimates.WeakTerminalDissipation
open Set Filter MeasureTheory intervalIntegral
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Preserve a signed interior source up to both actual traces. Strong
continuity is required only at the given datum. The outer endpoint is
tested weakly against its own fixed terminal vector. -/
theorem finite_HL_signed_endpoint (U : ℝ → CellL2) (F : ℝ → ℝ) {T : ℝ} (tp : 0≤T)
    (weak : ∀ z,Continuous (fun r=>inner ℝ (U r) z)) (initial : ContinuousAt (fun r=>‖U r‖^2) 0)
    (int : IntervalIntegrable F volume 0 T)
    (interior : ∀ a h,0<a → a<h → h<T → ‖U h‖^2-‖U a‖^2≤∫ r in a..h,F r) :
    ‖U T‖^2-‖U 0‖^2≤∫ r in 0..T,F r := by
  rcases tp.eq_or_lt with same|T0
  · subst T;simp
  let G:=fun r=>∫ u in 0..r,F u
  have continuousG : ContinuousOn G (Icc 0 T) := by
    simpa only [uIcc_of_le tp] using continuousOn_primitive_interval' int left_mem_uIcc
  have interior0 (h : ℝ) (hp : 0<h) (hT : h<T) : ‖U h‖^2-‖U 0‖^2≤G h := by
    have : NeBot (𝓝[Ioo 0 h] (0:ℝ)) := mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [closure_Ioo hp.ne];exact ⟨le_rfl,hp.le⟩)
    have sub : Ioo (0:ℝ) h⊆Icc 0 T := fun _ hz=>⟨hz.1.le,hz.2.le.trans hT.le⟩
    have zero := ((continuousG 0 ⟨le_rfl,tp⟩).mono sub).tendsto
    have left : Tendsto (fun r=>‖U h‖^2-‖U r‖^2) (𝓝[Ioo 0 h] 0) (𝓝 (‖U h‖^2-‖U 0‖^2)) := (tendsto_const_nhds (x:=‖U h‖^2)).sub (initial.tendsto.mono_left nhdsWithin_le_nhds)
    have right := (tendsto_const_nhds (x:=G h)).sub zero
    have bound := le_of_tendsto_of_tendsto left right (by
      filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioo 0 h)] with a ha
      have i1:=int.mono_set (show uIcc 0 a⊆uIcc 0 T by rw [uIcc_of_le ha.1.le,uIcc_of_le tp];exact Icc_subset_Icc_right (ha.2.le.trans hT.le))
      have i2:=int.mono_set (show uIcc a h⊆uIcc 0 T by rw [uIcc_of_le ha.2.le,uIcc_of_le tp];exact Icc_subset_Icc ha.1.le hT.le)
      have add:=intervalIntegral.integral_add_adjacent_intervals i1 i2
      have f:=interior a h ha.1 ha.2 hT
      dsimp only [G];linarith only [add,f])
    simpa only [G,intervalIntegral.integral_same,sub_zero] using bound
  have : NeBot (𝓝[Ioo 0 T] T) := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_Ioo T0.ne];exact ⟨tp,le_rfl⟩)
  let A:=fun r=>2*inner ℝ (U r) (U T)-‖U T‖^2-‖U 0‖^2
  have Ac : Continuous A:=((continuous_const.mul (weak _)).sub continuous_const).sub continuous_const
  have bound := le_of_tendsto_of_tendsto (Ac.continuousWithinAt (x:=T) (s:=Ioo 0 T)).tendsto
    (((continuousG T ⟨tp,le_rfl⟩).mono Ioo_subset_Icc_self).tendsto) (by
      filter_upwards [self_mem_nhdsWithin (a:=T) (s:=Ioo 0 T)] with r hr
      have x:=sq_nonneg ‖U r-U T‖
      rw [norm_sub_sq_real] at x
      dsimp only [A]
      linarith only [x,interior0 r hr.1 hr.2])
  dsimp only [A,G] at bound
  rw [real_inner_self_eq_norm_sq] at bound
  linarith only [bound]
end KS.Stability
