import KS.Stability.Localization.QuarticTerminalTrace
import KS.Stability.PhysicalSpace.ActualNormalizedCutoffSources
import KS.Stability.Estimates.FixedCompactFourierData

open MeasureTheory Set Filter
open scoped FourierTransform ContDiff Topology

namespace KS.Stability

/-- Continuity of a compactly supported time-dependent jet suffices
for the terminal convolution limit. The qualitative bound used in
this step does not occur in the local derivative estimate. -/
theorem localQuartic_compact_jet_terminal_trace
    {ε a b l r : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) (hab : a < b)
    (g : ℝ → ℝ → ℂ) (x : ℝ)
    (hC : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ (univ : Set ℝ)))
    (hCtip : ContinuousAt (Function.uncurry g) (b,x))
    (hZero : ∀ t ∈ Icc a b, ∀ y ∉ Icc l r, g t y = 0) :
    Tendsto (fun δ => ∫ y, 𝓕⁻ (localQuarticMultiplier 0 ε δ) (x-y)*g (b-δ) y)
      (𝓝[>] (0 : ℝ)) (𝓝 (g b x)) := by
  have hc : ContinuousOn (fun p : ℝ × ℝ => ‖g p.1 p.2‖) (Icc a b ×ˢ Icc l r) :=
    (hC.mono (fun _ hp => ⟨hp.1,mem_univ _⟩)).norm
  obtain ⟨B,hB⟩ := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hc).bddAbove
  have hA (t : ℝ) (ht : t ∈ Icc a b) (y : ℝ) : ‖g t y‖ ≤ max 0 B := by
    by_cases hy : y ∈ Icc l r
    · exact (hB (mem_image_of_mem _ (show (t,y) ∈ Icc a b ×ˢ Icc l r from ⟨ht,hy⟩))).trans (le_max_right _ _)
    · rw [hZero t ht y hy,norm_zero]
      exact le_max_left _ _
  have hF (t : ℝ) (ht : t ∈ Icc a b) : Continuous (g t) := by
    have H := hC.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z (_ : z ∈ (univ : Set ℝ)) => show (t,z) ∈ Icc a b ×ˢ (univ : Set ℝ) from ⟨ht,mem_univ _⟩)
    simpa only [continuousOn_univ,Function.comp_def,Function.uncurry,id] using H
  have hI (δ : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) (b-a)) : b-δ ∈ Icc a b :=
    ⟨by have h := hδ.2; linarith,sub_le_self _ hδ.1.le⟩
  have h := localQuartic_terminal_trace_tendsto hε g b x (b-a) (max 0 B)
    (sub_pos.mpr hab) (le_max_left _ _) (hA b ⟨hab.le,le_rfl⟩ x) hCtip
    (fun δ hδ => hF _ (hI δ hδ)) (fun δ hδ => hA _ (hI δ hδ))
  apply h.congr'
  exact Eventually.of_forall fun δ => by
    let K := 𝓕⁻ (localQuarticMultiplier 0 ε δ)
    have E := (volume.measurePreserving_sub_left x).integral_comp
      (MeasurableEquiv.subLeft x).measurableEmbedding (fun y => K y*g (b-δ) (x-y))
    simpa only [Function.comp_def,sub_sub_cancel] using E.symm


end KS.Stability
