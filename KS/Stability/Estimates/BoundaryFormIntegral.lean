import KS.Stability.Estimates.InteriorToEndpointPair
import KS.Stability.Estimates.PairedFormIntegrable
open Set Filter MeasureTheory intervalIntegral
open scoped Topology InnerProduct
namespace KS.Stability
/-- No derivative trace is required at the initial or terminal time. -/
theorem boundary_form_integral (T : ℝ) (ht : 0≤T) (F G Q P : Lp CellL2 2 (volume : Measure ℝ))
    (E H : ℝ → ℝ) (c0 : ContinuousWithinAt E (Ioi 0) 0) (cT : ContinuousAt E T)
    (hi : IntervalIntegrable H volume 0 T)
    (h : ∀ a b : ℝ,0<a → a≤b → b<T →
      E b-E a=(∫ r in a..b,inner ℝ (F r) (Q r))-(∫ r in a..b,inner ℝ (G r) (P r))+(∫ r in a..b,H r)) :
    E T-E 0=∫ r in 0..T,inner ℝ (F r) (Q r)-inner ℝ (G r) (P r)+H r := by
  have hf : Integrable (fun r => inner ℝ (F r) (Q r)) volume := MeasureTheory.L2.integrable_inner F Q
  have hg : Integrable (fun r => inner ℝ (G r) (P r)) volume := MeasureTheory.L2.integrable_inner G P
  apply interior_to_endpoint_pair ht E _ c0 cT ((hf.intervalIntegrable.sub hg.intervalIntegrable).add hi)
  intro a b ha hab hb
  have hi' : IntervalIntegrable H volume a b := hi.mono_set (by
    rw [uIcc_of_le hab,uIcc_of_le ht]; exact Icc_subset_Icc ha.le hb.le)
  rw [intervalIntegral.integral_add (hf.intervalIntegrable.sub hg.intervalIntegrable) hi',
    intervalIntegral.integral_sub hf.intervalIntegrable hg.intervalIntegrable]
  exact h a b ha hab hb
end KS.Stability