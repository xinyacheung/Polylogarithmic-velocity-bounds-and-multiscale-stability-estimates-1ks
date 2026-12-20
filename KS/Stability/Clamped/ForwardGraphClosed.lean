import KS.Stability.Estimates.WeakTerminalDissipation
open Set Filter MeasureTheory intervalIntegral
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Strong continuity is used only at the data endpoint. Compact interior
protection thus suffices, even if the buffer vanishes at the two cut times. -/
theorem actual_forward_graph_open_initial (E D : ℝ → ℝ) (T L : ℝ) (hT : 0≤T)
    (iE : IntervalIntegrable E volume 0 T) (iD : IntervalIntegrable D volume 0 T)
    (cont : ContinuousAt E 0)
    (law : ∀ a h,0<a → a<h → h<T → E h-E a+(∫ r in a..h,D r)≤L*(∫ r in a..h,E r)) :
    ∀ h,0≤h → h<T → E h-E 0+(∫ r in 0..h,D r)≤L*(∫ r in 0..h,E r) := by
  intro h hh ht
  rcases hh.eq_or_lt with he|hpos
  · subst h;simp
  have : NeBot (𝓝[Ioo 0 h] (0:ℝ)) := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_Ioo hpos.ne];exact ⟨le_rfl,hh⟩)
  let A := fun r => ∫ t in 0..r,D t
  let B := fun r => ∫ t in 0..r,E t
  have mono : Ioo (0:ℝ) h⊆Icc 0 T := fun _ h => ⟨h.1.le,h.2.le.trans ht.le⟩
  have primitive (F : ℝ → ℝ) (I : IntervalIntegrable F volume 0 T) :
      Tendsto (fun r => ∫ t in 0..r,F t) (𝓝[Ioo 0 h] 0) (𝓝 0) := by
    have c := continuousOn_primitive_interval' I left_mem_uIcc
    rw [uIcc_of_le hT] at c
    have u := (c 0 ⟨le_rfl,hT⟩).mono mono
    simpa only [intervalIntegral.integral_same] using u.tendsto
  have da := primitive D iD
  have eb := primitive E iE
  have left : Tendsto (fun r => E h-E r+(A h-A r)) (𝓝[Ioo 0 h] 0) (𝓝 (E h-E 0+(A h-0))) :=
    (tendsto_const_nhds.sub (cont.tendsto.mono_left nhdsWithin_le_nhds)).add (tendsto_const_nhds.sub da)
  have right : Tendsto (fun r => L*(B h-B r)) (𝓝[Ioo 0 h] 0) (𝓝 (L*(B h-0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub eb)
  have H := le_of_tendsto_of_tendsto left right (by
    filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioo 0 h)] with a ha
    have diff (F : ℝ → ℝ) (I : IntervalIntegrable F volume 0 T) :
        (∫ r in 0..h,F r)-(∫ r in 0..a,F r)=∫ r in a..h,F r := by
      have i1 := I.mono_set (show uIcc 0 a⊆uIcc 0 T by rw [uIcc_of_le ha.1.le,uIcc_of_le hT];exact Icc_subset_Icc_right ((mono ha).2))
      have i2 := I.mono_set (show uIcc a h⊆uIcc 0 T by rw [uIcc_of_le ha.2.le,uIcc_of_le hT];exact Icc_subset_Icc ha.1.le ht.le)
      linarith only [intervalIntegral.integral_add_adjacent_intervals i1 i2]
    simpa only [A,B,diff D iD,diff E iE] using law a h ha.1 ha.2 ht)
  simpa only [sub_zero] using H
/-- Keeps the raw graph dissipation at the actual weak final trace. -/
theorem actual_forward_graph_closed (E D : ℝ → ℝ) (T L : ℝ) (hT : 0≤T) (hL : 0≤L)
    (trace : ∃ U : ℝ → CellL2,(∀ z,Continuous (fun r => inner ℝ (U r) z)) ∧ ∀ r,‖U r‖^2=E r)
    (iE : IntervalIntegrable E volume 0 T) (iD : IntervalIntegrable D volume 0 T)
    (dpos : ∀ r,0≤D r) (cont : ContinuousAt E 0)
    (law : ∀ a h,0<a → a<h → h<T → E h-E a+(∫ r in a..h,D r)≤L*(∫ r in a..h,E r)) :
    ∀ b∈Icc 0 T,E b+(∫ r in 0..b,D r)≤E 0*Real.exp (L*b) := by
  obtain ⟨U,weak,eq⟩ := trace
  have Eeq : (fun r => ‖U r‖^2)=E := funext eq
  have H := actual_forward_graph_open_initial E D T L hT iE iD cont law
  have I : ∀ h,0≤h → h<T → ‖U h‖^2-‖U 0‖^2+(∫ r in 0..h,D r)≤
      L*(∫ r in 0..h,‖U r‖^2) := by simpa only [eq] using H
  simpa only [eq] using weak_terminal_dissipation U D T L hT hL weak
    (Eeq.symm ▸ iE) iD dpos I
end KS.Stability