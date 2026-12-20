import KS.Stability.Estimates.FixedCompactCutoffFourierTime
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open MeasureTheory Set Filter
open scoped FourierTransform ContDiff Topology

namespace KS.Stability

/-- A compactly supported Cⁿ field and its first n spatial jets are
integrable without spending a norm of the uncut function. -/
theorem integrable_iteratedDeriv_of_fixed_compact_cutoff {f : ℝ → ℂ}
    {l r : ℝ} {n : ℕ} (hf : ContDiff ℝ n f) (hzero : ∀ x ∉ Icc l r, f x = 0)
    {j : ℕ} (hj : j ≤ n) : Integrable (iteratedDeriv j f) := by
  have hc : Continuous (iteratedDeriv j f) := hf.continuous_iteratedDeriv j (by exact_mod_cast hj)
  have he (x : ℝ) (hx : x ∉ Icc l r) : iteratedDeriv j f x = 0 := by
    have H₀ : ∀ᶠ z in 𝓝 x, z ∈ (Icc l r)ᶜ := isClosed_Icc.isOpen_compl.mem_nhds hx
    have H : f =ᶠ[𝓝 x] fun _ : ℝ => (0 : ℂ) := H₀.mono fun z hz => hzero z hz
    rw [H.iteratedDeriv_eq,iteratedDeriv_fun_const_zero]
  have hs : Function.support (iteratedDeriv j f) ⊆ Icc l r :=
    fun x hx => by_contra fun hn => hx (he x hn)
  have hk : HasCompactSupport (iteratedDeriv j f) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hs isClosed_Icc)
  exact hc.integrable_of_hasCompactSupport hk

/-- Joint continuity on a fixed compact time and spatial box yields
continuity of each whole-line Fourier coefficient, with no exterior
PDE data. -/
theorem fourier_continuousOn_of_fixed_compact_cutoff {f : ℝ → ℝ → ℂ}
    {a b l r : ℝ} (hF : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ (univ : Set ℝ)))
    (hZero : ∀ t ∈ Icc a b, ∀ x ∉ Icc l r, f t x = 0) (ξ : ℝ) :
    ContinuousOn (fun t => 𝓕 (f t) ξ) (Icc a b) := by
  let J := Icc a b
  let I := Icc l r
  let c := fun x : ℝ => Complex.exp ((↑(-2*Real.pi*(x*ξ)) : ℂ)*Complex.I)
  have hc : Continuous c := by dsimp [c]; fun_prop
  have hnorm (x : ℝ) : ‖c x‖ = 1 := by
    dsimp only [c]
    rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    simp
  have e (t : ℝ) : 𝓕 (f t) ξ = ∫ y,c y*f t y := by
    rw [Real.fourier_eq']
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp only [c,Real.inner_apply,smul_eq_mul]
  simp_rw [e]
  have compact : IsCompact (J ×ˢ I) := isCompact_Icc.prod isCompact_Icc
  have hd : ContinuousOn (fun p : ℝ × ℝ => ‖f p.1 p.2‖) (J ×ˢ I) :=
    (hF.mono (fun _ hp => ⟨hp.1,mem_univ _⟩)).norm
  obtain ⟨B,hB⟩ := (compact.image_of_continuousOn hd).bddAbove
  let M := I.indicator (fun _ : ℝ => max 0 B)
  have hMi : Integrable M := by
    rw [show M = I.indicator (fun _ => max 0 B) from rfl,integrable_indicator_iff isClosed_Icc.measurableSet]
    exact integrableOn_const (by simp [Real.volume_Icc])
  refine continuousOn_of_dominated (bound := M) ?_ ?_ hMi ?_
  · intro t ht
    have H := hF.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x (_ : x ∈ (univ : Set ℝ)) => show (t,x) ∈ J ×ˢ (univ : Set ℝ) from ⟨ht,mem_univ _⟩)
    have hcont : Continuous (f t) := by simpa only [continuousOn_univ,Function.comp_def,Function.uncurry,id] using H
    exact (hc.mul hcont).aestronglyMeasurable
  · intro t ht
    apply Eventually.of_forall
    intro x
    rw [norm_mul,hnorm,one_mul]
    by_cases h : x ∈ I
    · rw [show M x = _ from indicator_of_mem h _]
      exact (hB (mem_image_of_mem _ (show (t,x) ∈ J ×ˢ I from ⟨ht,h⟩))).trans (le_max_right _ _)
    · rw [hZero t ht x h,norm_zero,show M x = 0 from indicator_of_notMem h _]
  · apply Eventually.of_forall
    intro x
    exact continuousOn_const.mul
      (hF.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun t ht => show (t,x) ∈ J ×ˢ (univ : Set ℝ) from ⟨ht,mem_univ _⟩))


end KS.Stability
