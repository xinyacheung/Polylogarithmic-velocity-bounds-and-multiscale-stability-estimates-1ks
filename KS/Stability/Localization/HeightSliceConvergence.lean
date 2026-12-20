import KS.Stability.Localization.JointHeightVelocityCompactness
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal NNReal Topology
namespace KS.Stability
/-- Strong spacetime fourth convergence gives one subsequence on which the
whole spatial fourth error tends to zero at almost every common time. -/
theorem local_height_slice_convergence {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] (f : ℕ→α×β→ℝ)
    (pos : ∀ n z,0≤f n z) (int : ∀ n,Integrable (f n) (μ.prod ν))
    (lim : Tendsto (fun n => ∫ z,f n z ∂(μ.prod ν)) atTop (𝓝 0)) :
    ∃ sub : ℕ→ℕ, StrictMono sub ∧ ∀ᵐ t ∂μ,Tendsto (fun n => ∫ x,f (sub n) (t,x) ∂ν) atTop (𝓝 0) := by
  let e := fun n t => ∫ x,f n (t,x) ∂ν
  have ep (n : ℕ) (t : α) : 0≤e n t := integral_nonneg (fun x => pos n (t,x))
  have ei (n : ℕ) : Integrable (e n) μ := (int n).integral_prod_left
  have eLp (n : ℕ) : eLpNorm (e n-(0:α→ℝ)) 1 μ=ENNReal.ofReal (∫ z,f n z ∂(μ.prod ν)) := by
    rw [sub_zero,integral_prod _ (int n)]
    change eLpNorm (e n) 1 μ=ENNReal.ofReal (∫ t,e n t ∂μ)
    rw [eLpNorm_one_eq_lintegral_enorm (ei n).aestronglyMeasurable,ofReal_integral_eq_lintegral_ofReal (ei n) (Eventually.of_forall (ep n))]
    exact lintegral_congr (fun t => Real.enorm_eq_ofReal (ep n t))
  have endpoint : Tendsto (fun n => eLpNorm (e n-(0:α→ℝ)) 1 μ) atTop (𝓝 0) := by
    simpa only [eLp,ENNReal.ofReal_zero,Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp lim
  obtain ⟨sub,mon,good⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero endpoint).exists_seq_tendsto_ae
  exact ⟨sub,mon,good⟩
end KS.Stability
