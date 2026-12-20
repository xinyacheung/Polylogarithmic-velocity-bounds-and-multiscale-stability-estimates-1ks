import KS.Stability.Ritz.PrimitiveMoments
open Set MeasureTheory
namespace KS.Stability
instance : SigmaFinite ritzHalfMeasure:=by dsimp only [ritzHalfMeasure];infer_instance
/-- Actual regularity of the two kernels and the chosen physical curvature
representative, before the potential is introduced. -/
theorem shock_ritz_halfline_kernel_data (g : ℝ→ℝ) (gm : Measurable g)
    (localg : ∀ x≥0,IntervalIntegrable g volume 0 x) :
    (Measurable (fun z : ℝ×ℝ=>ritzRamp z.1 z.2*g z.2) ∧
      ∀ᵐ x ∂ritzHalfMeasure,Integrable (fun s=>ritzRamp x s*g s) ritzHalfMeasure) ∧
    (Measurable (fun z : ℝ×ℝ=>ritzStep z.1 z.2*g z.2) ∧
      ∀ᵐ x ∂ritzHalfMeasure,Integrable (fun s=>ritzStep x s*g s) ritzHalfMeasure) := by
  let S:= {z : ℝ×ℝ | 0<z.2 ∧ z.2≤z.1}
  have sm : MeasurableSet S:=(measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst)
  have ramp : (fun z:ℝ×ℝ=>ritzRamp z.1 z.2)=S.indicator (fun z=>z.1-z.2):=by
    funext z;by_cases m:z.2∈Ioc (0:ℝ) z.1
    · have h:z∈S:=m;simp [ritzRamp,m,h]
    · have h:z∉S:=m;simp [ritzRamp,m,h]
  have step : (fun z:ℝ×ℝ=>ritzStep z.1 z.2)=S.indicator (fun _=>1):=by
    funext z;by_cases m:z.2∈Ioc (0:ℝ) z.1
    · have h:z∈S:=m;simp [ritzStep,m,h]
    · have h:z∉S:=m;simp [ritzStep,m,h]
  have good : ∀ᵐ x ∂ritzHalfMeasure,0<x:=ae_restrict_mem measurableSet_Ioi
  have move (x) (h : ℝ→ℝ) (hi : IntegrableOn h (Ioc 0 x)) : Integrable ((Ioc 0 x).indicator h) ritzHalfMeasure:=
    (hi.integrable_indicator measurableSet_Ioc).mono_measure Measure.restrict_le_self
  constructor
  · constructor
    · apply Measurable.mul _ (gm.comp measurable_snd);rw [ramp];exact (measurable_fst.sub measurable_snd).indicator sm
    · filter_upwards [good] with x xp
      have hh : IntervalIntegrable (fun s=>(x-s)*g s) volume 0 x:=(localg x xp.le).continuousOn_mul (show Continuous (fun s:ℝ=>x-s) from continuous_const.sub continuous_id).continuousOn
      have eq : (fun s=>ritzRamp x s*g s)=(Ioc 0 x).indicator (fun s=>(x-s)*g s):=by
        funext s;by_cases m : s∈Ioc 0 x <;> simp [ritzRamp,m]
      rw [eq];exact move x (fun s=>(x-s)*g s) ((intervalIntegrable_iff_integrableOn_Ioc_of_le xp.le).mp hh)
  · constructor
    · apply Measurable.mul _ (gm.comp measurable_snd);rw [step];exact measurable_const.indicator sm
    · filter_upwards [good] with x xp
      have eq : (fun s=>ritzStep x s*g s)=(Ioc 0 x).indicator g:=by
        funext s;by_cases m : s∈Ioc 0 x <;> simp [ritzStep,m]
      rw [eq];exact move x g ((intervalIntegrable_iff_integrableOn_Ioc_of_le xp.le).mp (localg x xp.le))
end KS.Stability