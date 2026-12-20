import KS.Stability.Estimates.WeakTestDensityLimit
import KS.Stability.Estimates.SmoothSpaceTimeTest
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Each slot uses a genuine L²×L² density on the time interval. No
spatial regularity or continuity of the limiting coefficient is required. -/
theorem smooth_slot_limit {a b : ℝ} (hab : a≤b) (j : ℕ → ℝ → Fin 3 → C(ℝ,ℝ))
    (cj : ∀ n,Continuous (fun r => restrictTriple (j n r))) (i : Fin 3)
    (g : ℝ → ℝ → ℝ) (K : ℝ) (x y : ℝ → CellL2)
    (hx : MemLp x 2 (volume.restrict (Ioc a b))) (hy : MemLp y 2 (volume.restrict (Ioc a b)))
    (hb : ∀ n,∀ᵐ r ∂volume.restrict (Ioc a b),∀ᵐ u ∂cellMeasure,|j n r i u|≤K)
    (hc : ∀ᵐ r ∂volume.restrict (Ioc a b),∀ᵐ u ∂cellMeasure,Tendsto (fun n => j n r i u) atTop (𝓝 (g r u))) :
    (∀ n,IntervalIntegrable (fun r => inner ℝ (x r) (cellMulC (j n r i) (y r))) volume a b) ∧
    Tendsto (fun n => ∫ r in a..b,inner ℝ (x r) (cellMulC (j n r i) (y r))) atTop
      (𝓝 (∫ r in a..b,roughCellPair (g r) (x r) (y r))) := by
  have H (n : ℕ) : IntervalIntegrable (fun r => inner ℝ (x r) (cellMulC (j n r i) (y r))) volume a b :=
    by
      change IntervalIntegrable (fun r => spatialTestPair i (x r) (y r) (restrictTriple (j n r))) volume a b
      exact integrable_dual_test (X := SpatialTestCoefficients) hab (fun r => spatialTestPair i (x r) (y r))
        (spatial_test_pair_integrable i x y hx hy) (fun r => restrictTriple (j n r)) (cj n)
  refine ⟨H,?_⟩
  simp_rw [intervalIntegral.integral_of_le hab]
  exact time_cell_pair_bounded_limit (fun n r => j n r i) g K x y hx hy
    (fun n => ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (H n)).aestronglyMeasurable) hb hc
end KS.Stability