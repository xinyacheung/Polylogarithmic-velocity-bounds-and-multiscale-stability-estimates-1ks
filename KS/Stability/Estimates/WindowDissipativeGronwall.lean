import KS.Stability.Estimates.AccumulatedRateGronwall
import KS.Stability.Estimates.PairedIntegralTerminal
open Set Filter MeasureTheory intervalIntegral
open scoped Topology
namespace KS.Stability
/-- Keep the entire curvature integral, with no second exponential or
fixed per-slab factor. Only the original energy enters the right side. -/
theorem window_dissipative_gronwall (E D : ℝ → ℝ) (T L : ℝ) (hT : 0≤T) (hL : 0≤L)
    (hE : IntervalIntegrable E volume 0 T) (hD : IntervalIntegrable D volume 0 T)
    (hD0 : ∀ t,0≤D t)
    (H : ∀ t,0≤t → t<T → E t-E 0+(∫ r in 0..t,D r)≤L*(∫ r in 0..t,E r)) :
    ∀ b,0≤b → b<T → E b+(∫ r in 0..b,D r)≤E 0*Real.exp (L*b) := by
  intro b hb hbt
  let I := fun t => ∫ r in 0..t,D r
  let F := fun t => E t+I t
  have intD := continuousOn_primitive_interval' hD left_mem_uIcc
  rw [uIcc_of_le hT] at intD
  have sub (t : ℝ) (ht : t ∈ Icc 0 b) : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1,uIcc_of_le hT]; exact Icc_subset_Icc_right (ht.2.trans hbt.le)
  have intI (t : ℝ) (ht : t ∈ Icc 0 b) : IntervalIntegrable I volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    apply intD.mono
    simpa only [uIcc_of_le hT] using sub t ht
  have intF (t : ℝ) (ht : t ∈ Icc 0 b) : IntervalIntegrable F volume 0 t :=
    (hE.mono_set (sub t ht)).add (intI t ht)
  have h0 : F 0=E 0 := by simp [F,I]
  have HG := accumulated_rate_gronwall F (fun _ => L) hb intervalIntegrable_const
    ((intF b ⟨hb,le_rfl⟩).const_mul L) (Eventually.of_forall fun _ => hL) (by
      intro t ht
      rw [h0,intervalIntegral.integral_const_mul]
      have m := intervalIntegral.integral_mono_on ht.1 (hE.mono_set (sub t ht)) (intF t ht)
        (fun r hr => le_add_of_nonneg_right (intervalIntegral.integral_nonneg hr.1 (fun z _ => hD0 z)))
      have H' := H t ht.1 (ht.2.trans_lt hbt)
      change E t+I t≤_
      dsimp only [I]
      linarith only [H',mul_le_mul_of_nonneg_left m hL])
  simpa only [h0,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm b L] using HG
end KS.Stability