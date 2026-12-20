import KS.Stability.Localization.QuarticTerminalError

open MeasureTheory Set Filter
open scoped FourierTransform Topology

namespace KS.Stability

/-- The extra terminal heat layer converges to the real end trace even
when the input is sampled at the earlier time (t-delta). -/
theorem localQuartic_terminal_trace_tendsto
    {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) (f : ℝ → ℝ → ℂ) (t x d₀ A : ℝ)
    (hd₀ : 0 < d₀) (hA : 0 ≤ A) (hf₀ : ‖f t x‖ ≤ A)
    (hC : ContinuousAt (fun z : ℝ × ℝ => f z.1 z.2) (t,x))
    (hf : ∀ δ ∈ Ioc (0 : ℝ) d₀, Continuous (f (t-δ)))
    (hF : ∀ δ ∈ Ioc (0 : ℝ) d₀, ∀ y, ‖f (t-δ) y‖ ≤ A) :
    Tendsto (fun δ => ∫ y, 𝓕⁻ (localQuarticMultiplier 0 ε δ) y * f (t-δ) (x-y))
      (𝓝[>] (0 : ℝ)) (𝓝 (f t x)) := by
  obtain ⟨B,hB,H⟩ := localQuartic_zero_kernel_approx_error
  apply Metric.tendsto_nhds.mpr
  intro ε₀ hε₀
  let η := ε₀/(4*(B+1))
  have hη : 0 < η := div_pos hε₀ (by positivity)
  have heta : B*η ≤ ε₀/4 := by
    change B*(ε₀/(4*(B+1))) ≤ ε₀/4
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
    nlinarith only [hε₀.le]
  obtain ⟨d,hd,hNear⟩ := Metric.continuousAt_iff.mp hC η hη
  obtain ⟨C,hC₀,HE⟩ := H d hd
  have hTail : Tendsto (fun δ : ℝ => 2*A*C*δ^(1/4 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have H₀ : ContinuousAt (fun δ : ℝ => δ^(1/4 : ℝ)) 0 :=
      Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))
    have h : ContinuousAt (fun δ : ℝ => (2*A*C)*δ^(1/4 : ℝ)) 0 :=
      continuousAt_const.mul H₀
    simpa only [Real.zero_rpow (by norm_num : (1/4 : ℝ) ≠ 0),mul_zero] using
      h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have htE : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 2*A*C*δ^(1/4 : ℝ) < ε₀/2 :=
    hTail.eventually (Iio_mem_nhds (half_pos hε₀))
  have htP : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  have htD₀ : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < d := Iio_mem_nhds hd
  have htD := htD₀.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have htR₀ : ∀ᶠ δ in 𝓝 (0 : ℝ), δ ∈ Iio (min 1 d₀) := Iio_mem_nhds (lt_min zero_lt_one hd₀)
  have htR := htR₀.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  filter_upwards [htE,htP,htD,htR] with δ hE hδ hδD hδR
  have hin : δ ∈ Ioc 0 1 := ⟨hδ,hδR.le.trans (min_le_left _ _)⟩
  have hin₀ : δ ∈ Ioc 0 d₀ := ⟨hδ,hδR.le.trans (min_le_right _ _)⟩
  let g := fun y => f (t-δ) (x-y)
  have hg : Continuous g := (hf δ hin₀).comp (continuous_const.sub continuous_id)
  have hN (y : ℝ) (hy : |y| < d) : ‖g y-f t x‖ ≤ η := by
    have hb : dist (t-δ,x-y) (t,x) < d := by
      rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,
        show t-δ-t = -δ by ring,show x-y-x = -y by ring,abs_neg,abs_neg,abs_of_pos hδ]
      exact max_lt hδD hy
    have H := hNear hb
    exact (by simpa only [Complex.dist_eq,g] using H : ‖g y-f t x‖ < η).le
  have H := HE ε hε δ hin g (f t x) A η hA hη.le hg.aestronglyMeasurable
    (Eventually.of_forall fun _ => hF δ hin₀ _) hf₀ (Eventually.of_forall hN)
  rw [Complex.dist_eq]
  exact H.trans_lt (by linarith only [heta,hE,hε₀])


end KS.Stability
