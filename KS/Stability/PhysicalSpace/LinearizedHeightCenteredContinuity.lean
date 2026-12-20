import KS.Stability.PhysicalSpace.LinearizedHeightConvolutionPDE
import KS.Stability.PhysicalSpace.LinearizedHeightH3Tail
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BoundedContinuousFunction

namespace KS.Stability

/-- On a bounded output interval a compact convolution kernel can be
integrated over one fixed input interval, for every time parameter. -/
theorem continuousOn_centered_integral_on_band {𝔸 : Type*}
    [NormedRing 𝔸] [NormedSpace ℝ 𝔸] [CompleteSpace 𝔸]
    (G : ℝ × ℝ → 𝔸) (hG : Continuous G)
    (ρ : ℝ → 𝔸) (hρ : Continuous ρ) (hs : HasCompactSupport ρ)
    {l r : ℝ} (hlr : l ≤ r) :
    ContinuousOn (fun p : ℝ × ℝ => ∫ y : ℝ, ρ (p.2-y) * G (p.1,y))
      ((univ : Set ℝ) ×ˢ Icc l r) := by
  obtain ⟨K, hK, hsK⟩ := exists_compact_iff_hasCompactSupport.mpr hs
  obtain ⟨B, hB⟩ := hK.bddAbove_image continuous_abs.continuousOn
  let R := max 0 B
  let lo := l - R - 1
  let hi := r + R + 1
  have hlo : lo ≤ hi := by dsimp [lo, hi, R]; linarith [le_max_left 0 B]
  let F (p : ℝ × ℝ) (y : ℝ) := ρ (p.2-y) * G (p.1,y)
  have hc : Continuous (Function.uncurry F) := by
    exact (hρ.comp ((continuous_snd.comp continuous_fst).sub continuous_snd)).mul
      (hG.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  have hInt : Continuous (fun p : ℝ × ℝ => ∫ y in lo..hi, F p y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hc lo hi
  apply hInt.continuousOn.congr
  intro p hp
  change (∫ y : ℝ, F p y) = ∫ y in lo..hi, F p y
  rw [intervalIntegral.integral_of_le hlo]
  apply (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
  intro y hy
  have hun : p.2-y ∉ K := by
    intro hk
    have hh : |p.2-y| ≤ R := (hB (mem_image_of_mem _ hk)).trans (le_max_right _ _)
    have hEnd := abs_le.mp hh
    apply hy
    exact ⟨by dsimp [lo]; linarith [hp.2.1], by dsimp [hi]; linarith [hp.2.2]⟩
  dsimp only [F]
  rw [hsK _ hun, zero_mul]

/-- Joint continuity on compact rectangles provides a measurable extension
by clamping both coordinates. -/
theorem boundedMeasurableOnRect_of_continuousOn {a c l r : ℝ}
    (hac : a ≤ c) (hlr : l ≤ r) (F : ℝ × ℝ → ℝ)
    (hF : ContinuousOn F (Icc a c ×ˢ Icc l r)) :
    BoundedMeasurableOnRect (Icc a c ×ˢ Icc l r) F := by
  let S := Icc a c ×ˢ Icc l r
  let C := fun p : ℝ × ℝ => ((Set.projIcc a c hac p.1 : ℝ), (Set.projIcc l r hlr p.2 : ℝ))
  have hc : Continuous C :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
  have hCS (p : ℝ × ℝ) : C p ∈ S := ⟨(Set.projIcc a c hac p.1).property,
    (Set.projIcc l r hlr p.2).property⟩
  refine (BoundedMeasurableOnRect.continuousOn (isCompact_Icc.prod isCompact_Icc)
    (hF.comp_continuous hc hCS)).congr ?_
  intro p hp
  have ce : C p = p := by
    apply Prod.ext
    · exact congrArg Subtype.val (Set.projIcc_of_mem (a := a) (b := c) hac hp.1)
    · exact congrArg Subtype.val (Set.projIcc_of_mem (a := l) (b := r) hlr hp.2)
  exact congrArg F ce


end KS.Stability
