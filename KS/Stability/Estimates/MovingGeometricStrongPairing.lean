import KS.Stability.PhysicalSpace.ActualMovingStrongJets
import KS.Stability.PhysicalSpace.ActualFiniteAncestorWeight
import KS.Stability.FiniteIntervals.DeepGeometryIntegral

open Set Filter MeasureTheory SchwartzMap LineDeriv
open scoped NNReal ENNReal BigOperators Topology

namespace KS.Stability

/-- A fixed bounded measurable coefficient preserves the genuine
strong squared-test limit, without replacing the test by a density
bound. This is used with the same signed finite-envelope coefficient. -/
theorem physical_strong_sq_pairing {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {l : Filter ι} (c : Ω → ℝ) (hc : MemLp c ∞ μ)
    (u : ι → Ω → ℝ) (U : Ω → ℝ)
    (hu : ∀ i, MemLp (u i) 2 μ) (hU : MemLp U 2 μ)
    (hlim : Tendsto (fun n => (hu n).toLp (u n)) l (𝓝 (hU.toLp U))) :
    Tendsto (fun n => ∫ x, c x*(u n x)^2 ∂μ) l (𝓝 (∫ x, c x*(U x)^2 ∂μ)) := by
  have E := strong_jet_pairing μ c hc (fun n => (hu n).toLp (u n))
    (fun n => (hu n).toLp (u n)) (hU.toLp U) (hU.toLp U) hlim hlim
  have es (n : ι) :
      (∫ x, c x*((hu n).toLp (u n) x)*((hu n).toLp (u n) x) ∂μ) =
      ∫ x, c x*(u n x)^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [(hu n).coeFn_toLp] with x hx
    rw [hx]
    ring
  have el : (∫ x, c x*(hU.toLp U x)*(hU.toLp U x) ∂μ) = ∫ x, c x*(U x)^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [hU.coeFn_toLp] with x hx
    rw [hx]
    ring
  rw [el] at E
  exact E.congr (fun n => es n)


end KS.Stability
