import KS.Stability.Ritz.FiniteTail
open Set MeasureTheory Filter
namespace KS.Stability
/-- Removing the unsupported input coordinates yields the two physical
tail moments in the archived script, with coefficient two and x³/3. -/
theorem shock_ritz_finite_tail_physical (V D g : ℝ→ℝ) {L : ℝ} (lp : 0≤L)
    (vm : Measurable V) (dm : Measurable D) (gm : Measurable g)
    (gi : MemLp g 2 ritzHalfMeasure)
    (v : IntegrableOn (fun x=>|V x| *(x^3/3)) (Ioi 0))
    (d : IntegrableOn (fun x=>|D x| *x) (Ioi 0)) :
    let μ:=ritzHalfMeasure
    let cut:=(Iic L).indicator g
    let E:=∫ s,(g s)^2 ∂μ
    let form:=fun (f:ℝ→ℝ)=>(∫ x,V x*(∫ s,ritzRamp x s*f s ∂μ)^2 ∂μ)+
                            (∫ x,D x*(∫ s,ritzStep x s*f s ∂μ)^2 ∂μ)
    |form g-form cut|≤2*((∫ x in Ioi L,|V x| *(x^3/3))+(∫ x in Ioi L,|D x| *x))*E:=by
  intro μ cut E form
  have E0 : 0≤E:=integral_nonneg (fun _=>sq_nonneg _)
  have cutm : Measurable cut:=gm.indicator measurableSet_Iic
  have ci : MemLp cut 2 μ:=MemLp.indicator measurableSet_Iic.nullMeasurableSet gi
  have ce : (∫ s,(cut s)^2 ∂μ)≤E:=by
    apply integral_mono ci.integrable_sq gi.integrable_sq
    intro s;by_cases m:s≤L <;> simp [cut,m,sq_nonneg]
  have good : ∀ᵐ x ∂μ,0<x:=ae_restrict_mem measurableSet_Ioi
  have meas (f : ℝ→ℝ) (fm : Measurable f) (fi : MemLp f 2 μ) :
      Measurable (fun x=>∫ s,ritzRamp x s*f s ∂μ) ∧ Measurable (fun x=>∫ s,ritzStep x s*f s ∂μ):=by
    have dat:=shock_ritz_halfline_kernel_data f fm (fun x xp=>(intervalIntegrable_iff_integrableOn_Ioc_of_le xp).mpr (by
      have sub : Ioc (0:ℝ) x⊆Ioi 0:=fun _ h=>h.1
      have localf:=fi.mono_measure (Measure.restrict_mono_set (μ:=volume) sub)
      exact localf.integrable (by norm_num)))
    exact ⟨dat.1.1.stronglyMeasurable.integral_prod_right'.measurable,dat.2.1.stronglyMeasurable.integral_prod_right'.measurable⟩
  have sm (x s : ℝ) (hx : x≤L) : ritzRamp x s*g s=ritzRamp x s*cut s ∧ ritzStep x s*g s=ritzStep x s*cut s:=by
    by_cases h:s≤L
    · simp [cut,h]
    · have off : s∉Ioc (0:ℝ) x:=fun m=>h (m.2.trans hx)
      simp [ritzRamp,ritzStep,off]
  have c1 x hx:=shock_ritz_sharp_primitive g gi (x:=x) hx
  have c2 x hx:=shock_ritz_sharp_primitive cut ci (x:=x) hx
  have R:=shock_ritz_actual_tail_component μ V (fun x=>∫ s,ritzRamp x s*g s ∂μ)
    (fun x=>∫ s,ritzRamp x s*cut s ∂μ) (fun x=>x^3/3) L E
    (meas g gm gi).1.aestronglyMeasurable (meas cut cutm ci).1.aestronglyMeasurable vm
    (good.mono (fun x hx=>by have z : 0<x:=hx;positivity)) E0 v
    (good.mono (fun x hx=>(c1 x hx.le).1))
    (good.mono (fun x hx=>(c2 x hx.le).1.trans (mul_le_mul_of_nonneg_left ce (by positivity))))
    (fun x hx=>integral_congr_ae (Eventually.of_forall fun s=>(sm x s hx).1))
  have S:=shock_ritz_actual_tail_component μ D (fun x=>∫ s,ritzStep x s*g s ∂μ)
    (fun x=>∫ s,ritzStep x s*cut s ∂μ) id L E
    (meas g gm gi).2.aestronglyMeasurable (meas cut cutm ci).2.aestronglyMeasurable dm
    (good.mono (fun _ h=>h.le)) E0 d (good.mono (fun x hx=>(c1 x hx.le).2))
    (good.mono (fun x hx=>(c2 x hx.le).2.trans (mul_le_mul_of_nonneg_left ce hx.le)))
    (fun x hx=>integral_congr_ae (Eventually.of_forall fun s=>(sm x s hx).2))
  have eq (f : ℝ→ℝ) : (∫ x in Ioi L,f x ∂μ)=∫ x in Ioi L,f x:=by
    dsimp only [μ,ritzHalfMeasure]
    rw [Measure.restrict_restrict measurableSet_Ioi,inter_eq_left.mpr (Ioi_subset_Ioi lp)]
  rw [eq] at R S
  dsimp only [form]; rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add R S).trans_eq (by dsimp only [id_eq];ring))
end KS.Stability