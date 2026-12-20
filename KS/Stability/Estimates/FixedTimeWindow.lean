import KS.Stability.Estimates.EnergyTimeAveragePair
import Mathlib.MeasureTheory.Function.Holder
open Set Filter MeasureTheory
open scoped ENNReal Topology InnerProduct
namespace KS.Stability
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

noncomputable def timeWindow (s : Set ℝ) (hs : MeasurableSet s) :
    Lp E 2 (volume : Measure ℝ) →L[ℝ] Lp E 2 (volume : Measure ℝ) :=
  let ψ := s.indicator (fun _ : ℝ => (1:ℝ))
  let hp := (memLp_top_const (μ := (volume : Measure ℝ)) (1:ℝ)).indicator hs.nullMeasurableSet
  (ContinuousLinearMap.lsmul ℝ ℝ (E := E)).holderL volume ∞ 2 2 (hp.toLp ψ)

omit [CompleteSpace E] in
theorem time_window_ae (s : Set ℝ) (hs : MeasurableSet s) (G : Lp E 2 (volume : Measure ℝ)) :
    timeWindow s hs G =ᵐ[(volume : Measure ℝ)] s.indicator (fun r => G r) := by
  let ψ := s.indicator (fun _ : ℝ => (1:ℝ))
  let hp := (memLp_top_const (μ := (volume : Measure ℝ)) (1:ℝ)).indicator hs.nullMeasurableSet
  apply ((ContinuousLinearMap.lsmul ℝ ℝ (E := E)).coeFn_holder (r := 2) (hp.toLp ψ) G).trans
  filter_upwards [hp.coeFn_toLp] with r hr
  change (hp.toLp ψ : ℝ → ℝ) r • G r=_
  rw [hr]
  by_cases h : r ∈ s <;> simp [h]

theorem windowed_time_average_pairing (F G : Lp E 2 (volume : Measure ℝ)) (a b : ℝ) (hab : a ≤ b) (h : ℝ) (hh : 0 ≤ h) :
    inner ℝ (∫ z in (0:ℝ)..h,timeTranslation F z) (timeWindow (Ioc a b) measurableSet_Ioc G)=
      ∫ r in a..b,inner ℝ (∫ t in r..(r+h),F t) (G r) := by
  rw [time_average_pairing _ _ _ hh,intervalIntegral.integral_of_le hab,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [time_window_ae (Ioc a b) measurableSet_Ioc G] with r hr
  rw [hr]
  by_cases hx : r ∈ Ioc a b <;> simp [hx]

end KS.Stability
