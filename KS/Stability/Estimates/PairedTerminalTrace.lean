import KS.Stability.Estimates.SameWallPairBalance
open Set Filter MeasureTheory
open scoped Topology
namespace KS.Stability
/-- The terminal pairing uses only weak continuity of the forward state when
the reverse state is strongly continuous at the terminal datum. -/
theorem constant_pair_terminal (T : ℝ) (ht : 0≤T) (E : ℝ → ℝ)
    (hc : ContinuousAt E T) (h : ∀ b ∈ Ico 0 T,E b=E 0) : E T=E 0 := by
  rcases ht.eq_or_lt with he|hi
  · rw [← he]
  have : NeBot (𝓝[Ico 0 T] T) := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_Ico hi.ne]; exact ⟨ht,le_rfl⟩)
  apply tendsto_nhds_unique (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ico 0 T)))
  exact (tendsto_const_nhds (x := E 0)).congr'
    (by filter_upwards [self_mem_nhdsWithin (s := Ico 0 T) (a := T)] with r hr; exact (h r hr).symm)
end KS.Stability
