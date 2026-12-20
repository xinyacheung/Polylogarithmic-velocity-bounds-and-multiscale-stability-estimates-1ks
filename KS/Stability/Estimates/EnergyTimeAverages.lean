import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum
open MeasureTheory Filter
open scoped Topology
namespace KS.Stability
private def timeAdd : C(ℝ,C(ℝ,ℝ)) :=
  (⟨fun p : ℝ × ℝ => p.2+p.1,continuous_snd.add continuous_fst⟩ : C(ℝ × ℝ,ℝ)).curry
private theorem timeAdd_preserves (s : ℝ) : MeasurePreserving (timeAdd s) volume volume :=
  measurePreserving_add_right (volume : Measure ℝ) s

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
noncomputable def timeTranslation (u : Lp E 2 (volume : Measure ℝ)) : C(ℝ,Lp E 2 (volume : Measure ℝ)) :=
  ⟨fun s => Lp.compMeasurePreserving (timeAdd s) (timeAdd_preserves s) u,
    continuous_const.compMeasurePreservingLp timeAdd.continuous timeAdd_preserves (by norm_num)⟩

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem time_translation_zero (u : Lp E 2 (volume : Measure ℝ)) : timeTranslation u 0=u := by
  change Lp.compMeasurePreserving (fun x : ℝ => x+0) _ u=u
  simp only [add_zero]; exact Lp.compMeasurePreserving_id_apply u

/-- Steklov averages of a time profile in the energy space converge strongly in L². -/
theorem time_average_limit (u : Lp E 2 (volume : Measure ℝ)) :
    Tendsto (fun h : ℝ => h⁻¹ • ∫ s in (0:ℝ)..h,timeTranslation u s) (𝓝[≠] 0) (𝓝 u) := by
  let G := timeTranslation u
  have H := intervalIntegral.integral_hasDerivAt_right (a := (0:ℝ)) (b := (0:ℝ))
    (G.continuous.intervalIntegrable (μ := volume) 0 0)
    (G.continuous.stronglyMeasurableAtFilter volume _) G.continuous.continuousAt
  have D := hasDerivAt_iff_tendsto_slope.mp H
  have eqn (h : ℝ) : slope (fun r : ℝ => ∫ s in (0:ℝ)..r,G s) 0 h=h⁻¹ • ∫ s in (0:ℝ)..h,G s := by
    rw [slope_def_module,sub_zero,intervalIntegral.integral_same,sub_zero]
  have D' := D.congr (fun h => eqn h)
  rw [show G 0=u from time_translation_zero u] at D'
  exact D'

end KS.Stability
