import KS.Stability.Estimates.TruncatedInverseLinearity

open MeasureTheory Set Filter
open scoped FourierTransform BigOperators

namespace KS.Stability

/-- On a strictly positive lag window, the spatial kernel acts on
the actual compact source at each time, rather than on a frozen
or linearized substitute for that source. -/
theorem localQuartic_compact_source_inverse {a b d l r ε : ℝ} (hd : 0 < d)
    (hab : a ≤ b-d) (hb : b-a ≤ 1) (hε : ε ∈ Icc (0 : ℝ) 1) (j : ℕ)
    (x : ℝ) (f : ℝ → ℝ → ℂ)
    (hF : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ (univ : Set ℝ)))
    (hZero : ∀ t ∈ Icc a b, ∀ x ∉ Icc l r, f t x = 0) :
    𝓕⁻ (fun ξ => ∫ t in a..(b-d),localQuarticMultiplier j ε (b-t) ξ*𝓕 (f t) ξ) x =
      ∫ t in a..(b-d), ∫ y, 𝓕⁻ (localQuarticMultiplier j ε (b-t)) (x-y)*f t y := by
  let H := fun t ξ => localQuarticMultiplier j ε (b-t) ξ*𝓕 (f t) ξ
  have hI : Integrable (Function.uncurry H) ((volume.restrict (Ioc a (b-d))).prod volume) :=
    localQuartic_compact_source_positive_age_integrable hε hd hb j hF hZero
  rw [inverseFourier_intervalIntegral_of_integrable hab x hI]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hab] at ht
  have ht' : t ∈ Icc a b := ⟨ht.1,ht.2.trans (sub_le_self _ hd.le)⟩
  have hτ : b-t ∈ Ioc (0 : ℝ) 1 := ⟨by have hh := ht.2; linarith,
    (sub_le_sub_left ht.1 _).trans hb⟩
  have hfc : Continuous (f t) := by
    have H₀ := hF.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z (_ : z ∈ (univ : Set ℝ)) => show (t,z) ∈ Icc a b ×ˢ (univ : Set ℝ) from ⟨ht',mem_univ _⟩)
    simpa only [continuousOn_univ,Function.comp_def,Function.uncurry,id] using H₀
  have hS : Function.support (f t) ⊆ Icc l r :=
    fun z hz => by_contra fun hn => hz (hZero t ht' z hn)
  have hfcpt : HasCompactSupport (f t) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hS isClosed_Icc)
  obtain ⟨B,hB⟩ := (isCompact_Icc.image hfc.norm).bddAbove
  refine localQuartic_fourier_inversion_pointwise j hε hτ (f t)
    (hfc.integrable_of_hasCompactSupport hfcpt) hfc (max 0 B) (le_max_left _ _) ?_ x
  intro y
  by_cases hy : y ∈ Icc l r
  · exact (hB (mem_image_of_mem _ hy)).trans (le_max_right _ _)
  · rw [hZero t ht' y hy,norm_zero]
    exact le_max_left _ _


end KS.Stability
