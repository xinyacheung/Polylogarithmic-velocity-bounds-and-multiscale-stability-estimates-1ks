import KS.Stability.Localization.SmoothedJetConvergence
open MeasureTheory Filter
open scoped ENNReal Topology
namespace KS.Stability
/-- A common physical fourth-strong sequence and its two genuine
averaging prices suffice for convergence of both test derivatives. -/
theorem local_smooth_jets_from_physical_prices {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (u X m T : ℕ→Z→ℝ) (w : Lp ℝ 4 μ) (Q e : ℕ→ℝ)
    (lu : ∀ n,MemLp (u n) 4 μ) (lx : ∀ n,MemLp (X n) 4 μ)
    (lm : ∀ n,MemLp (m n) 4 μ) (lt : ∀ n,MemLp (T n) 4 μ)
    (err : ∀ n,∀ᵐ z ∂μ,|T n z+m n z/2|≤e n)
    (ec : Tendsto e atTop (𝓝 0)) (qc : Tendsto Q atTop (𝓝 0))
    (us : Tendsto (fun n => ∫ z,(u n z-w z)^4 ∂μ) atTop (𝓝 0))
    (xc : ∀ n,(∫ z,(X n z-u n z)^4 ∂μ)≤Q n)
    (mc : ∀ n,(∫ z,(m n z-(u n z)^2)^2 ∂μ)≤Real.sqrt (Q n)*Real.sqrt
      (128*(8*((∫ z,(w z)^4 ∂μ)+∫ z,(u n z-w z)^4 ∂μ))+8*Q n)) :
    (∀ n,Integrable (fun z => (X n z-w z)^4) μ) ∧
    (∀ n,Integrable (fun z => (T n z+(w z)^2/2)^2) μ) ∧
    Tendsto (fun n => ∫ z,(X n z-w z)^4 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ z,(T n z+(w z)^2/2)^2 ∂μ) atTop (𝓝 0) := by
  have fourth {f : Z→ℝ} (hf : MemLp f 4 μ) : Integrable (fun z => (f z)^4) μ := by
    simpa only [Real.norm_eq_abs,Even.pow_abs (by decide : Even 4)] using hf.integrable_norm_pow (p:=4) (by decide)
  have sqL {f : Z→ℝ} (hf : MemLp f 4 μ) : MemLp (fun z => (f z)^2) 2 μ :=
    (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.pow 2)).mpr (by
      simpa only [Pi.pow_apply,←pow_mul,show (2:ℕ)*2=4 by decide] using fourth hf)
  have second {f : Z→ℝ} (hf : MemLp f 2 μ) : Integrable (fun z => (f z)^2) μ :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have w4 := Lp.memLp w
  have ix (n : ℕ) := fourth ((lx n).sub w4)
  have it (n : ℕ) : Integrable (fun z => (T n z+(w z)^2/2)^2) μ := by
    have H := second (((lt n).mono_exponent (by norm_num : (2:ℝ≥0∞)≤4)).add ((sqL w4).const_mul (1/2:ℝ)))
    simpa only [Pi.add_apply,one_div,one_mul,mul_comm (2:ℝ)⁻¹,div_eq_mul_inv] using H
  refine ⟨ix,it,local_smoothed_jet_convergence μ u X m T w e
    (fun n => fourth ((lx n).sub (lu n))) (fun n => fourth ((lu n).sub w4))
    (fun n => second (((lm n).mono_exponent (by norm_num : (2:ℝ≥0∞)≤4)).sub (sqL (lu n))))
    (fun n => second ((sqL (lu n)).sub (sqL w4))) ix it err 
    (squeeze_zero (fun n => integral_nonneg fun z => by positivity) xc qc) us ?_ ?_ ec⟩
  · have H := qc.sqrt.mul (((((tendsto_const_nhds (x:=(∫ z,(w z)^4 ∂μ))).add us).const_mul 8).const_mul 128).add (qc.const_mul 8)).sqrt
    apply squeeze_zero (fun n => integral_nonneg fun z => by positivity) mc
    simpa only [Real.sqrt_zero,zero_mul] using H
  · exact local_fourth_to_square μ u w w4.aestronglyMeasurable (fun n => (lu n).aestronglyMeasurable)
      (fourth w4) (fun n => fourth ((lu n).sub w4)) us
end KS.Stability