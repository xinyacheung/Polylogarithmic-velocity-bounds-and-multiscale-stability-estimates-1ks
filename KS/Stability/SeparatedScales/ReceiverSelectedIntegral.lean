import KS.Stability.DeepWings.ActualSelectedShapeIntegrable
import KS.Stability.DeepWings.ActualLocalPhaseSelection
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- On one fixed laboratory box a continuous spatial curvature kernel has an
integrable square along any measurable bounded minimizing phase. Only the
original closed positive time interval is used to establish the bounds. -/
theorem separated_scale_receiver_selected_integral {a b c d L H : ℝ}
    (ab:a≤b) (cd:c≤d) (lh:L≤H) (J:(ℝ×ℝ)×ℝ→ℝ) (p:ℝ→ℝ) (mp:Measurable p)
    (bound:∀ t∈Icc a b,p t∈Icc L H)
    (co:ContinuousOn J ((Icc a b ×ˢ Icc L H) ×ˢ Icc c d)) :
    IntervalIntegrable (fun t=>∫ x in c..d,(J ((t,p t),x))^2) volume a b := by
  let K:=(Icc a b ×ˢ Icc L H) ×ˢ Icc c d
  let clip:=fun w:(ℝ×ℝ)×ℝ=>(((projIcc a b ab w.1.1:ℝ),(projIcc L H lh w.1.2:ℝ)),(projIcc c d cd w.2:ℝ))
  have C:Continuous clip:=by dsimp only [clip];fun_prop
  have maps : MapsTo clip univ K:=fun w _=>⟨⟨(projIcc a b ab w.1.1).property,(projIcc L H lh w.1.2).property⟩,(projIcc c d cd w.2).property⟩
  have cj : Continuous (J∘clip):=continuousOn_univ.mp (co.comp C.continuousOn maps)
  obtain ⟨B,hB⟩:=((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).exists_bound_of_continuousOn co
  let g:=fun w:ℝ×ℝ=>(J (clip ((w.1,p w.1),w.2)))^2
  have m : Measurable g:=(cj.measurable.comp ((measurable_fst.prodMk (mp.comp measurable_fst)).prodMk measurable_snd)).pow_const 2
  let ν:=(volume:Measure ℝ).restrict (Ioc c d)
  let G:=fun t=>∫ x,g (t,x) ∂ν
  have I : Measurable G:=(m.stronglyMeasurable.integral_prod_right' (ν:=ν)).measurable
  have mag (w:ℝ×ℝ) : g w≤B^2:=by
    have H:=hB (clip ((w.1,p w.1),w.2)) (maps (mem_univ _))
    exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using H) 2)
  have boundG(t:ℝ) : ‖G t‖≤B^2*(d-c):=by
    have gI:Integrable (fun x=>g (t,x)) ν:=(integrable_const (B^2)).mono'
      ((m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) (Eventually.of_forall (fun x=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact mag (t,x)))
    have eq:0≤G t:=integral_nonneg (fun _=>sq_nonneg _)
    rw [Real.norm_eq_abs,abs_of_nonneg eq]
    have H:=integral_mono_ae gI (integrable_const (B^2)) (Eventually.of_forall (fun x=>mag (t,x)))
    simpa only [integral_const,smul_eq_mul,ν,measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr cd),mul_comm] using H
  have Gi:IntervalIntegrable G volume a b:=by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ab).mpr
    exact (integrable_const (B^2*(d-c))).mono' I.aestronglyMeasurable (Eventually.of_forall boundG)
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ab).mpr
  apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le ab).mp Gi).congr_fun _ measurableSet_Ioc
  intro t ht
  change (∫ x,g (t,x) ∂ν)=(∫ x in c..d,(J ((t,p t),x))^2)
  rw [intervalIntegral.integral_of_le cd]
  exact setIntegral_congr_fun measurableSet_Ioc (fun x hx=>by
    dsimp only [g,clip]
    rw [projIcc_of_mem ab (Ioc_subset_Icc_self ht),projIcc_of_mem lh (bound t (Ioc_subset_Icc_self ht)),projIcc_of_mem cd (Ioc_subset_Icc_self hx)])

end KS.Stability


