import KS.Stability.FiniteIntervals.ProtectedHLMinimum

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology

namespace KS.Stability

theorem finiteProtectedHLDeficit_initial (H : ℝ → ℝ → ℝ)
    (a b t₀ t₁ x : ℝ) :
    finiteProtectedHLDeficit H a b t₀ t₁ x t₀=0 := by
  simp only [finiteProtectedHLDeficit,sub_self]

/-- The vanishing age limit is the true terminal slice, with no future
extension and no selected differentiable path of minimizers. -/
theorem finiteProtectedHLValue_terminal {H : ℝ → ℝ → ℝ}
    {a b t₀ t₁ x M : ℝ} (ht : t₀<t₁) (hM : 0≤M) (hx : x∈Icc a b)
    (hH : ∀ t∈Ioo t₀ t₁,∀ y∈Icc a b,∀ z∈Icc a b,|H t y-H t z|≤M*|y-z|)
    (hc : ContinuousAt (fun t => H t x) t₁) :
    Tendsto (fun t => finiteProtectedHLValue (H t) a b (t₁-t) x)
      (𝓝[<] t₁) (𝓝 (H t₁ x)) := by
  have hh : Tendsto (fun t => H t x) (𝓝[<] t₁) (𝓝 (H t₁ x)) :=
    hc.continuousWithinAt.tendsto
  have hz : Tendsto (fun t : ℝ => (t₁-t)*M^2/2) (𝓝[<] t₁) (𝓝 (0 : ℝ)) := by
    simpa only [sub_self,zero_mul,zero_div] using
      (show ContinuousWithinAt (fun t : ℝ => (t₁-t)*M^2/2) (Iio t₁) t₁ from
        (by fun_prop : Continuous (fun t : ℝ => (t₁-t)*M^2/2)).continuousWithinAt).tendsto
  have hl : Tendsto (fun t => H t x-(t₁-t)*M^2/2) (𝓝[<] t₁) (𝓝 (H t₁ x)) := by
    simpa only [sub_zero] using hh.sub hz
  have hb : ∀ᶠ t in 𝓝[<] t₁,
      H t x-(t₁-t)*M^2/2≤finiteProtectedHLValue (H t) a b (t₁-t) x ∧
      finiteProtectedHLValue (H t) a b (t₁-t) x≤H t x := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds ht).filter_mono nhdsWithin_le_nhds] with t ht₁ ht₀
    exact finiteProtectedHLValue_bounds (sub_pos.mpr ht₁) hM hx (hH t ⟨ht₀,ht₁⟩)
  exact hl.squeeze' hh (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

theorem finiteProtectedHLDeficit_terminal {H : ℝ → ℝ → ℝ}
    {a b t₀ t₁ x M : ℝ} (ht : t₀<t₁) (hM : 0≤M) (hx : x∈Icc a b)
    (hH : ∀ t∈Ioo t₀ t₁,∀ y∈Icc a b,∀ z∈Icc a b,|H t y-H t z|≤M*|y-z|)
    (hc : ContinuousAt (fun t => H t x) t₁) :
    Tendsto (finiteProtectedHLDeficit H a b t₀ t₁ x)
      (𝓝[<] t₁) (𝓝 (H t₁ x-finiteProtectedHLValue (H t₀) a b (t₁-t₀) x)) := by
  exact (finiteProtectedHLValue_terminal ht hM hx hH hc).sub tendsto_const_nhds


end KS.Stability
