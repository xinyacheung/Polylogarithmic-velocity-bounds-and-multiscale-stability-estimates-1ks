import KS.Stability.Estimates.TruncatedFourierFubini
import KS.Stability.Estimates.FixedCompactFourierData

open MeasureTheory Set Filter
open scoped FourierTransform

namespace KS.Stability

/-- Fixed compact spatial support gives a uniform integrable majorant
without requiring a bound on the uncut background. -/
theorem fourier_joint_of_fixed_compact_cutoff {f : ℝ → ℝ → ℂ}
    {a b l r : ℝ} (hF : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ (univ : Set ℝ)))
    (hZero : ∀ t ∈ Icc a b, ∀ x ∉ Icc l r, f t x = 0) :
    ContinuousOn (fun p : ℝ × ℝ => 𝓕 (f p.1) p.2) (Icc a b ×ˢ (univ : Set ℝ)) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc a b, ∀ ξ, ‖𝓕 (f t) ξ‖ ≤ B := by
  let J := Icc a b
  let I := Icc l r
  let S := J ×ˢ (univ : Set ℝ)
  let c := fun x ξ : ℝ => Complex.exp ((↑(-2*Real.pi*(x*ξ)) : ℂ)*Complex.I)
  have hc : Continuous (Function.uncurry c) := by dsimp [c,Function.uncurry]; fun_prop
  have hn (x ξ : ℝ) : ‖c x ξ‖ = 1 := by
    dsimp only [c]
    rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    simp
  have e (p : ℝ × ℝ) : 𝓕 (f p.1) p.2 = ∫ y,c y p.2*f p.1 y := by
    rw [Real.fourier_eq']
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp only [c,Real.inner_apply,smul_eq_mul]
  have hd : ContinuousOn (fun p : ℝ × ℝ => ‖f p.1 p.2‖) (J ×ˢ I) :=
    (hF.mono (fun _ hp => ⟨hp.1,mem_univ _⟩)).norm
  obtain ⟨B,hB⟩ := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hd).bddAbove
  let M := I.indicator (fun _ : ℝ => max 0 B)
  have hMi : Integrable M := by
    rw [show M = I.indicator (fun _ => max 0 B) from rfl,integrable_indicator_iff isClosed_Icc.measurableSet]
    exact integrableOn_const (by simp [Real.volume_Icc])
  have hMn (x : ℝ) : 0 ≤ M x := by
    by_cases h : x ∈ I
    · rw [show M x = _ from indicator_of_mem h _]
      exact le_max_left _ _
    · rw [show M x = 0 from indicator_of_notMem h _]
  have hPoint (p : ℝ × ℝ) (hp : p ∈ S) (x : ℝ) : ‖c x p.2*f p.1 x‖ ≤ M x := by
    rw [norm_mul,hn,one_mul]
    by_cases h : x ∈ I
    · rw [show M x = _ from indicator_of_mem h _]
      exact (hB (mem_image_of_mem _ (show (p.1,x) ∈ J ×ˢ I from ⟨hp.1,h⟩))).trans (le_max_right _ _)
    · rw [hZero p.1 hp.1 x h,norm_zero,show M x = 0 from indicator_of_notMem h _]
  have hm (p : ℝ × ℝ) (hp : p ∈ S) :
      AEStronglyMeasurable (fun x => c x p.2*f p.1 x) volume := by
    have H := hF.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x (_ : x ∈ (univ : Set ℝ)) => show (p.1,x) ∈ S from ⟨hp.1,mem_univ _⟩)
    have hcont : Continuous (f p.1) := by simpa only [continuousOn_univ,Function.comp_def,Function.uncurry,id] using H
    exact ((hc.comp (continuous_id.prodMk continuous_const)).mul hcont).aestronglyMeasurable
  constructor
  · simp_rw [e]
    refine continuousOn_of_dominated (bound := M) hm (fun p hp => Eventually.of_forall (hPoint p hp)) hMi ?_
    apply Eventually.of_forall
    intro x
    exact ((hc.comp (continuous_const.prodMk continuous_snd)).continuousOn).mul
      (hF.comp (continuous_fst.prodMk continuous_const).continuousOn
        (fun p hp => show (p.1,x) ∈ S from ⟨hp.1,mem_univ _⟩))
  · refine ⟨∫ x,M x,integral_nonneg hMn,?_⟩
    intro t ht ξ
    have hp : (t,ξ) ∈ S := ⟨ht,mem_univ _⟩
    have hI := hMi.mono' (hm (t,ξ) hp) (Eventually.of_forall (hPoint (t,ξ) hp))
    rw [e (t,ξ)]
    exact (norm_integral_le_integral_norm _).trans (integral_mono hI.norm hMi (hPoint (t,ξ) hp))


end KS.Stability
