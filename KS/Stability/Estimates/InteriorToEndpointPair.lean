import KS.Stability.Estimates.PairedIntegralTerminal
open Set Filter MeasureTheory intervalIntegral
open scoped Topology
namespace KS.Stability
theorem interior_to_endpoint_pair {T : ℝ} (ht : 0≤T) (E H : ℝ → ℝ)
    (h0 : ContinuousWithinAt E (Ioi 0) 0) (hT : ContinuousAt E T)
    (hi : IntervalIntegrable H volume 0 T)
    (h : ∀ a b : ℝ,0<a → a≤b → b<T → E b-E a=∫ z in a..b,H z) :
    E T-E 0=∫ z in 0..T,H z := by
  apply paired_integral_terminal ht E H hT hi
  intro b hb
  rcases hb.1.eq_or_lt with he|hpos
  · rw [← he]; simp
  have : NeBot (𝓝[Ioo 0 b] 0) := left_nhdsWithin_Ioo_neBot hpos
  have hi' : IntervalIntegrable H volume 0 b :=
    hi.mono_set (by rw [uIcc_of_le hb.1,uIcc_of_le ht]; exact Icc_subset_Icc_right hb.2.le)
  have hi'' : IntegrableOn H (uIcc 0 b) volume := by
    rw [uIcc_of_le hb.1]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hb.1).mp hi'
  have hc := continuousOn_primitive_interval_left hi''
  rw [uIcc_of_le hb.1] at hc
  have L := (hc 0 ⟨le_rfl,hb.1⟩).mono (show Ioo 0 b ⊆ Icc 0 b from Ioo_subset_Icc_self)
  apply tendsto_nhds_unique ((tendsto_const_nhds (x := E b)).sub
    (h0.mono (show Ioo 0 b ⊆ Ioi 0 from fun _ hx => hx.1)))
  exact L.congr' (by filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioo 0 b)] with a ha
                     exact (h a b ha.1 ha.2.le hb.2).symm)
end KS.Stability
