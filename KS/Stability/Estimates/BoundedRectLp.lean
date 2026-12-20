import KS.Stability.Estimates.CompactMeasureRepresentative
import Mathlib.MeasureTheory.Function.Holder

open Set Filter MeasureTheory
open scoped ENNReal

namespace KS.Stability

/-- A measured coefficient on the genuine receiving rectangle has a
globally bounded representative. Its values are unchanged on that
rectangle and can be used in the strong weak-jet pairing. -/
theorem BoundedMeasurableOnRect.exists_bounded_indicator
    {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hS : MeasurableSet S) (hf : BoundedMeasurableOnRect S f)
    (μ : Measure (ℝ × ℝ)) :
    ∃ (g : ℝ × ℝ → ℝ) (K : ℝ), 0 ≤ K ∧ Measurable g ∧ MemLp g ∞ μ ∧
      EqOn g f S ∧ ∀ z, |g z| ≤ K := by
  obtain ⟨G,hG,hEq,K,hK,hB⟩ := hf
  let g := S.indicator G
  have hg : Measurable g := hG.indicator hS
  have hb (z : ℝ × ℝ) : |g z| ≤ K := by
    by_cases hz : z ∈ S
    · change |S.indicator G z| ≤ K
      rw [indicator_of_mem hz,hEq hz]
      exact hB z hz
    · change |S.indicator G z| ≤ K
      rw [indicator_of_notMem hz,abs_zero]
      exact hK
  refine ⟨g,K,hK,hg,?_,?_,hb⟩
  · exact memLp_top_of_bound hg.aestronglyMeasurable K
      (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hb z)
  · intro z hz
    exact (indicator_of_mem hz G).trans (hEq hz)


end KS.Stability
