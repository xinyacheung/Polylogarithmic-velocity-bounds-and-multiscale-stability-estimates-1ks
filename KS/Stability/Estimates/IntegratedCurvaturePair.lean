import KS.Stability.Estimates.FixedTimeWindow
open Set Filter MeasureTheory
open scoped ENNReal Topology InnerProduct
namespace KS.Stability
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem time_window_inner (F G : Lp E 2 (volume : Measure ℝ)) (a b : ℝ) (hab : a ≤ b) :
    inner ℝ F (timeWindow (Ioc a b) measurableSet_Ioc G)=∫ r in a..b,inner ℝ (F r) (G r) := by
  rw [MeasureTheory.L2.inner_def,intervalIntegral.integral_of_le hab,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [time_window_ae (Ioc a b) measurableSet_Ioc G] with r hr
  rw [hr]; by_cases hx : r ∈ Ioc a b <;> simp [hx]

variable [CompleteSpace E]

/-- Difference-quotient pairing on a fixed interior time window. The tests may
translate with the right endpoint or converge from another admissible family. -/
theorem integrated_curvature_pair (F G : Lp E 2 (volume : Measure ℝ)) (A : ℝ → Lp E 2 (volume : Measure ℝ))
    (hA : Tendsto A (𝓝[>] (0:ℝ)) (𝓝 G)) (a b : ℝ) (hab : a ≤ b) :
    Tendsto (fun h : ℝ => h⁻¹*(∫ r in a..b,inner ℝ (∫ t in r..(r+h),F t) (A h r)))
      (𝓝[>] 0) (𝓝 (∫ r in a..b,inner ℝ (F r) (G r))) := by
  let P := timeWindow (E := E) (Ioc a b) measurableSet_Ioc
  have B := (time_average_limit F).mono_left (nhdsWithin_mono 0 (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun _ h => ne_of_gt h))
  have C := B.inner (𝕜 := ℝ) (P.continuous.continuousAt.tendsto.comp hA)
  rw [← time_window_inner F G a b hab]
  refine C.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with h hh
  dsimp only [Function.comp_apply,P]
  rw [real_inner_smul_left,windowed_time_average_pairing F (A h) a b hab h hh.le]

end KS.Stability