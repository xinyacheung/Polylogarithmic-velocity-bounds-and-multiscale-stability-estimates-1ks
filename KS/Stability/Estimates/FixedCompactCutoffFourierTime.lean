import KS.Stability.Localization.CutoffFourierTime

open MeasureTheory Set Filter
open scoped FourierTransform Topology

namespace KS.Stability

/-- A compact spatial cutoff supplies a genuine dominated Fourier
time derivative on an interior time window. The hypotheses on the
height and on the time derivative are all restricted to that window. -/
theorem fourier_hasDerivAt_of_fixed_compact_cutoff
    {f f' : ℝ → ℝ → ℂ} {a s b l r : ℝ} (hs : s ∈ Ioo a b)
    (hF : ∀ t ∈ Ioo a b, Continuous (f t))
    (hCompact : ∀ t ∈ Ioo a b, ∀ x ∉ Icc l r, f t x = 0)
    (hFd : ContinuousOn (Function.uncurry f') (Ioo a b ×ˢ (univ : Set ℝ)))
    (hD : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun v => f v x) (f' t x) t)
    (ξ : ℝ) :
    HasDerivAt (fun t => 𝓕 (f t) ξ) (𝓕 (f' s) ξ) s := by
  let I := Icc l r
  let a' := (a+s)/2
  let b' := (s+b)/2
  let J := Icc a' b'
  have ha' : a < a' := by dsimp [a']; linarith only [hs.1]
  have hb' : b' < b := by dsimp [b']; linarith only [hs.2]
  have hs' : s ∈ Ioo a' b' := by dsimp [a',b']; constructor <;> linarith [hs.1,hs.2]
  have hJ : J ∈ 𝓝 s := Icc_mem_nhds hs'.1 hs'.2
  have hSub : J ⊆ Ioo a b := fun t ht => ⟨ha'.trans_le ht.1,ht.2.trans_lt hb'⟩
  have hC : IsCompact (J ×ˢ I) := isCompact_Icc.prod isCompact_Icc
  have hDOn : ContinuousOn (fun p : ℝ × ℝ => ‖f' p.1 p.2‖) (J ×ˢ I) :=
    (hFd.mono (fun _ hp => ⟨hSub hp.1,mem_univ _⟩)).norm
  obtain ⟨B,hB⟩ := (hC.image_of_continuousOn hDOn).bddAbove
  have hi (C : ℝ) : Integrable (I.indicator (fun _ : ℝ => C)) := by
    rw [integrable_indicator_iff isClosed_Icc.measurableSet]
    exact integrableOn_const (by simp [Real.volume_Icc])
  have hfI (t : ℝ) (ht : t ∈ J) : Integrable (f t) := by
    obtain ⟨M,hM⟩ := (isCompact_Icc.image (hF t (hSub ht)).norm).bddAbove
    apply (hi (max M 0)).mono' (hF t (hSub ht)).aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ I
    · rw [indicator_of_mem hx]
      exact (hM (mem_image_of_mem _ hx)).trans (le_max_left _ _)
    · rw [indicator_of_notMem hx,hCompact t (hSub ht) x hx,norm_zero]
  have hMeas : AEStronglyMeasurable (f' s) volume := by
    have hc : Continuous (f' s) := by
      have hh := hFd.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x (_ : x ∈ (univ : Set ℝ)) => show (s,x) ∈ Ioo a b ×ˢ (univ : Set ℝ) from ⟨hs,mem_univ _⟩)
      simpa only [continuousOn_univ,Function.comp_def,Function.uncurry,id] using hh
    exact hc.aestronglyMeasurable
  have hDbd : ∀ᵐ x ∂volume, ∀ t ∈ J, ‖f' t x‖ ≤ I.indicator (fun _ => max B 0) x := by
    apply Eventually.of_forall
    intro x t ht
    by_cases hx : x ∈ I
    · rw [indicator_of_mem hx]
      exact (hB (mem_image_of_mem _ (show (t,x) ∈ J ×ˢ I from ⟨ht,hx⟩))).trans (le_max_left _ _)
    · have hZero : HasDerivAt (fun v => f v x) 0 t :=
        (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq
          ((show ∀ᶠ v in 𝓝 t, v ∈ Ioo a b from Ioo_mem_nhds (hSub ht).1 (hSub ht).2).mono
            fun v hv => hCompact v hv x hx)
      have e := (hD t (hSub ht) x).unique hZero
      rw [e,norm_zero,indicator_of_notMem hx]
  exact fourier_hasDerivAt_of_local_dominated hJ hfI hMeas (hi (max B 0))
    hDbd (Eventually.of_forall fun x t ht => hD t (hSub ht) x) ξ


end KS.Stability
