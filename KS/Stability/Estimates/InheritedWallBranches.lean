import KS.Stability.Estimates.MixedWallReverseJet
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Each child side is either inherited from the mother or the corresponding
exterior half-line is cut off. Left and right choices are independent. -/
theorem mixed_support_of_sides {lc dc lm dm : ℝ} (hc : 0<dc) (f : C(ℝ,ℝ))
    (hL : lc=lm ∨ ∀ z≤0,f z=0) (hR : lc+dc=lm+dm ∨ ∀ z≥1,f z=0) :
    MixedWallSupport lc dc lm dm f := by
  intro x hx h
  by_cases hl : lc<x
  · have hr : lc+dc<x := lt_of_not_ge (fun hh => h ⟨hl,hh⟩)
    rcases hR with he|hz
    · exact False.elim ((he ▸ hr).not_ge hx.2)
    · apply hz
      apply (le_div_iff₀ hc).mpr
      linarith
  · rcases hL with he|hz
    · exact False.elim (hl (he ▸ hx.1))
    · exact hz _ (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hl)) hc.le)
end KS.Stability