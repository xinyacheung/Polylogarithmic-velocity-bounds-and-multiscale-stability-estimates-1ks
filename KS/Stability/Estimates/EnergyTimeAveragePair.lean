import KS.Stability.Estimates.EnergyShiftPairing
import Mathlib.Analysis.InnerProductSpace.Calculus
open Set Filter MeasureTheory
open scoped Topology InnerProduct
namespace KS.Stability
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
theorem inner_interval_integral_left (F : ℝ → E) (q : E) {a b : ℝ} (hab : a ≤ b) (hi : IntervalIntegrable F volume a b) :
    inner ℝ (∫ t in a..b,F t) q=∫ t in a..b,inner ℝ (F t) q := by
  rw [real_inner_comm q,intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab,← integral_inner (𝕜 := ℝ) hi.1 q]
  exact integral_congr_ae (Eventually.of_forall fun _ => real_inner_comm _ _)

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem L2_interval_integrable (F : Lp E 2 (volume : Measure ℝ)) (a b : ℝ) :
    IntervalIntegrable (fun r => F r) volume a b := by
  apply intervalIntegrable_iff.mpr
  let μ := (volume : Measure ℝ).restrict (uIoc a b)
  let : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have H : MemLp (fun r => F r) 2 μ := (Lp.memLp F).mono_measure Measure.restrict_le_self
  exact H.integrable (by norm_num)

theorem time_average_pairing (F G : Lp E 2 (volume : Measure ℝ)) (h : ℝ) (hh : 0 ≤ h) :
    inner ℝ (∫ z in (0:ℝ)..h,timeTranslation F z) G =
      ∫ r : ℝ,inner ℝ (∫ t in r..(r+h),F t) (G r) := by
  rw [inner_interval_integral_left _ _ hh ((timeTranslation F).continuous.intervalIntegrable ..)]
  calc
    _ = ∫ z in (0:ℝ)..h,∫ r : ℝ,inner ℝ (F (r+z)) (G r) := by
      apply intervalIntegral.integral_congr; intro z _
      dsimp only
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [time_translation_ae F z] with r hr; rw [hr]
    _ = ∫ r : ℝ,∫ z in (0:ℝ)..h,inner ℝ (F (r+z)) (G r) := by
      apply intervalIntegral_integral_swap
      rw [uIoc_of_le hh]; exact shift_pair_integrable F G h
    _ = _ := by
      apply integral_congr_ae; apply Eventually.of_forall; intro r
      have he := intervalIntegral.integral_comp_add_left (f := fun t => F t) (a := (0:ℝ)) (b := h) r
      rw [add_zero] at he
      dsimp only
      rw [← he]
      apply Eq.symm
      apply inner_interval_integral_left _ _ hh
      simpa only [sub_self,add_sub_cancel_left] using (L2_interval_integrable F r (r+h)).comp_add_left r
end KS.Stability