import KS.Stability.Estimates.PairedTerminalTrace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open Set Filter MeasureTheory intervalIntegral
open scoped Topology
namespace KS.Stability
/-- Extend an actual integrated shell law up to its terminal time using the
strong terminal trace on the reverse side and integrability of its density. -/
theorem paired_integral_terminal {T : ℝ} (ht : 0≤T) (E H : ℝ → ℝ)
    (hc : ContinuousAt E T) (hi : IntervalIntegrable H volume 0 T)
    (h : ∀ b ∈ Ico 0 T,E b-E 0=∫ z in 0..b,H z) :
    E T-E 0=∫ z in 0..T,H z := by
  rcases ht.eq_or_lt with he|hlt
  · subst T; simp
  have : NeBot (𝓝[Ico 0 T] T) := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_Ico hlt.ne]; exact ⟨ht,le_rfl⟩)
  have hc' := continuousOn_primitive_interval' hi left_mem_uIcc
  rw [uIcc_of_le ht] at hc'
  have Hlim := (hc' T ⟨ht,le_rfl⟩).mono (show Ico 0 T ⊆ Icc 0 T from Ico_subset_Icc_self)
  apply tendsto_nhds_unique ((hc.sub continuousAt_const).tendsto.mono_left (nhdsWithin_le_nhds (s := Ico 0 T)))
  exact Hlim.congr' (by filter_upwards [self_mem_nhdsWithin (a := T) (s := Ico 0 T)] with b hb; exact (h b hb).symm)
end KS.Stability
