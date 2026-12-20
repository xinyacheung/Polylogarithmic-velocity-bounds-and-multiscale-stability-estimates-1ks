import KS.Stability.Estimates.AccumulatedRateGronwall

open Set Filter MeasureTheory
namespace KS.Stability

/-- A positive-elapsed-time subwindow estimate propagates from the
original endpoint by continuity, without any extra factor at the trace. -/
theorem davies_gronwall_from_trace (f : ℝ → ℝ) (hf : Continuous f) {a b L : ℝ}
    (hab : a ≤ b) (hL : 0 ≤ L)
    (h : ∀ u ∈ Ioc a b, ∀ v ∈ Icc u b, f v-f u ≤ L*(∫ r in u..v, f r)) :
    f b ≤ f a * Real.exp (L*(b-a)) := by
  rcases hab.eq_or_lt with he|hlt
  · simp [he]
  have H (u : ℝ) (hu : u ∈ Ioc a b) : f b ≤ f u*Real.exp (L*(b-u)) := by
    have H := accumulated_rate_gronwall f (fun _ => L) hu.2 intervalIntegrable_const
      ((continuous_const.mul hf).intervalIntegrable u b) (.of_forall fun _ => hL) (by
        intro t ht
        rw [intervalIntegral.integral_const_mul]
        linarith only [h u hu t ht])
    simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm (b-u) L] using H
  have hc : IsClosed {u | f b ≤ f u*Real.exp (L*(b-u))} :=
    isClosed_le continuous_const (hf.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))))
  have ha : a ∈ closure (Ioc a b) := by rw [closure_Ioc hlt.ne]; exact ⟨le_rfl,hab⟩
  exact closure_minimal (fun x hx => H x hx) hc ha

end KS.Stability