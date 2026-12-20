import KS.Stability.Localization.KernelProbabilitySlice
import KS.Stability.Localization.InteractionBoxExtension
open Set MeasureTheory Filter
namespace KS.Stability
/-- Fixed-band physical smoothing has the same fourth-error price as the
worst single allowed translation, on the whole closed late rectangle.
The cut-off extension is used solely for measurability on finite measures. -/
theorem local_physical_mollification_error (u : ℝ→ℝ→ℝ) (a b s Q : ℝ)
    (ab : a≤b) (sp : 0<s) (ss : 2*s<1/2)
    (cu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ Icc (-1:ℝ) 1))
    (k : ℝ → ℝ) (π : Measure ℝ) [IsProbabilityMeasure π]
    (supp : Function.support k⊆Ioo s (2*s)) (supportπ : ∀ᵐ h ∂π,h∈Ioo s (2*s))
    (density : ∀ f : ℝ→ℝ,(∫ h,f h ∂π)=∫ h,k h*f h)
    (inc : ∀ h∈Icc s (2*s),(∫ t in a..b,∫ x in (-(1/2):ℝ)..1/2,(u t (x+h)-u t x)^4)≤Q) :
    let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (-(1/2):ℝ) (1/2)))
    (∫ z,(u z.1 z.2-(∫ y in (-1:ℝ)..1,k (y-z.2)*u z.1 y))^4 ∂μ)≤Q := by
  intro μ
  let l := (-(1/2):ℝ)
  let h := (1/2:ℝ)
  have lh : l≤h := by norm_num [l,h]
  obtain ⟨U,cont,⟨A,ap,cap⟩,agree⟩ := local_interaction_box_extension u ab (by norm_num : (-1:ℝ)≤1) cu
  let X := fun z : ℝ×ℝ => U z.1 z.2
  let V := fun z : ℝ×ℝ => fun θ : ℝ => U z.1 (z.2+θ)
  have su : StronglyMeasurable X := cont.stronglyMeasurable
  have cv : Continuous (Function.uncurry V) := cont.comp
    ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).add continuous_snd))
  have sv := cv.stronglyMeasurable
  let : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp⟩
  let : IsFiniteMeasure (volume.restrict (Ioc l h)) := ⟨by simp⟩
  let : IsFiniteMeasure μ := by change IsFiniteMeasure ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc l h))); infer_instance
  have rect (f g : ℝ→ℝ→ℝ) (cf : Continuous (Function.uncurry f))
      (eq : ∀ t∈Icc a b,∀ x∈Icc l h,f t x=g t x) :
      (∫ z,f z.1 z.2 ∂μ)=∫ t in a..b,∫ x in l..h,g t x := by
    have H := (finite_HL_rectangle_integrals ab lh f cf.continuousOn).2.2.2
    change (∫ z,f z.1 z.2 ∂μ)=_ at H; rw [H]
    apply intervalIntegral.integral_congr; rw [uIcc_of_le ab]; intro t ht
    apply intervalIntegral.integral_congr; rw [uIcc_of_le lh]; exact eq t ht
  have vs (z : ℝ × ℝ) : Integrable (V z) π := by
    apply memLp_one_iff_integrable.mp
    exact MemLp.of_bound (sv.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable A
      (Eventually.of_forall (fun h => cap _ _))
  have joint : Integrable (fun w : (ℝ × ℝ) × ℝ => (X w.1-V w.1 w.2)^4) (μ.prod π) := by
    apply memLp_one_iff_integrable.mp
    apply MemLp.of_bound (((su.comp_measurable measurable_fst).sub sv).pow 4).aestronglyMeasurable ((A+A)^4)
    refine Eventually.of_forall fun w => ?_
    change |(X w.1-V w.1 w.2)^4|≤(A+A)^4
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (cap _ _) (cap _ _))) 4
  have geom (x : ℝ) (hx : x∈Icc l h) : x∈Icc (-1:ℝ) 1 := ⟨by linarith only [hx.1,show (-1:ℝ)≤l by norm_num [l]],by linarith only [hx.2,show h≤1 by norm_num [h]]⟩
  have shift (x θ : ℝ) (hx : x∈Icc l h) (hz : θ∈Icc s (2*s)) : x+θ∈Icc (-1:ℝ) 1 := by
    change -(1/2)≤x ∧ x≤1/2 at hx
    constructor <;> linarith only [hx.1,hx.2,hz.1,hz.2,sp,ss]
  have budget : ∀ᵐ θ ∂π,(∫ z,(X z-V z θ)^4 ∂μ)≤Q := supportπ.mono fun θ hz => by
    have H := mem_Icc_of_Ioo hz
    have c := cont.comp (continuous_fst.prodMk (continuous_snd.add (continuous_const (y:=θ))))
    have cf : Continuous (Function.uncurry (fun t x => (U t x-U t (x+θ))^4)) := by
      apply ((cont.sub c).pow 4).congr; rintro ⟨t,x⟩; rfl
    apply (rect _ _ cf ?_).le.trans (inc θ H)
    intro t ht x hx
    rw [agree t ht _ (geom x hx),agree t ht _ (shift x θ hx H)]; ring
  have m := local_fourth_mollification μ π X V Q (Eventually.of_forall vs) joint
    ((su.sub sv.integral_prod_right').pow 4).aestronglyMeasurable budget
  have loc : ∀ᵐ z ∂μ,z∈Icc a b ×ˢ Icc l h := by
    dsimp only [μ]; rw [Measure.prod_restrict,←Measure.volume_eq_prod]
    exact (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono (fun z hz => ⟨mem_Icc_of_Ioc hz.1,mem_Icc_of_Ioc hz.2⟩)
  apply le_trans (le_of_eq (integral_congr_ae (loc.mono fun z hz => ?_))) m
  have P := local_kernel_probability_slice k π s z.2 sp ss hz.2 supp density (u z.1)
  have E : (∫ θ,V z θ ∂π)=∫ θ,u z.1 (z.2+θ) ∂π :=
    integral_congr_ae (supportπ.mono fun θ hh => agree _ hz.1 _ (shift _ _ hz.2 (mem_Icc_of_Ioo hh)))
  dsimp only [X]; rw [agree _ hz.1 _ (geom _ hz.2),E,P]

end KS.Stability


