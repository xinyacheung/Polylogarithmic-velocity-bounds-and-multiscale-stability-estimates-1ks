import KS.Stability.Localization.SquareSmoothingBounded
import KS.Stability.Localization.PhysicalMollificationError
open Set MeasureTheory Filter
namespace KS.Stability
theorem local_physical_square_mollification_error (u : ℝ→ℝ→ℝ) (a b s Q A₀ : ℝ)
    (ab : a≤b) (sp : 0<s) (ss : 2*s<1/2)
    (cu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ Icc (-1:ℝ) 1))
    (k : ℝ → ℝ) (π : Measure ℝ) [IsProbabilityMeasure π]
    (supp : Function.support k⊆Ioo s (2*s)) (supportπ : ∀ᵐ h ∂π,h∈Ioo s (2*s))
    (density : ∀ f : ℝ→ℝ,(∫ h,f h ∂π)=∫ h,k h*f h)
    (inc : ∀ h∈Icc s (2*s),(∫ t in a..b,∫ x in (-(1/2):ℝ)..1/2,(u t (x+h)-u t x)^4)≤Q)
    (mass : (∫ t in a..b,∫ x in (-(1/2):ℝ)..1/2,(u t x)^4)≤A₀) :
    let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (-(1/2):ℝ) (1/2)))
    (∫ z,((u z.1 z.2)^2-(∫ y in (-1:ℝ)..1,k (y-z.2)*(u z.1 y)^2))^2 ∂μ)≤Real.sqrt Q*Real.sqrt (128*A₀+8*Q) := by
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
  have ue : (∫ z,(X z)^4 ∂μ)≤A₀ := by
    apply le_trans _ mass
    exact (rect (fun t x => (U t x)^4) (fun t x => (u t x)^4)
      ((cont.pow 4).congr (fun z => by cases z; rfl)) (fun t ht x hx => congrArg (fun y : ℝ => y^4) (agree t ht x (geom _ hx)))).le
  have m := local_square_smoothing_bounded μ π X V Q A₀ A su sv (fun z => cap _ _) (fun z θ => cap _ _) budget ue
  have loc : ∀ᵐ z ∂μ,z∈Icc a b ×ˢ Icc l h := by
    dsimp only [μ]; rw [Measure.prod_restrict,←Measure.volume_eq_prod]
    exact (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono (fun z hz => ⟨mem_Icc_of_Ioc hz.1,mem_Icc_of_Ioc hz.2⟩)
  apply le_trans (le_of_eq (integral_congr_ae (loc.mono fun z hz => ?_))) m
  have P := local_kernel_probability_slice k π s z.2 sp ss hz.2 supp density (fun y => (u z.1 y)^2)
  have E : (∫ θ,(V z θ)^2 ∂π)=∫ θ,(u z.1 (z.2+θ))^2 ∂π :=
    integral_congr_ae (supportπ.mono fun θ hh => congrArg (fun x : ℝ => x^2) (agree _ hz.1 _ (shift _ _ hz.2 (mem_Icc_of_Ioo hh))))
  dsimp only [X]; rw [agree _ hz.1 _ (geom _ hz.2),E,P]
end KS.Stability
