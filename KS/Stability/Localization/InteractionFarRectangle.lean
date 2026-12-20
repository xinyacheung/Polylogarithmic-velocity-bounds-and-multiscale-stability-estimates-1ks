import KS.Stability.Localization.InteractionCubicKernel
import KS.Stability.Localization.InteractionBoxExtension
import KS.Stability.Localization.InteractionFarMean
open Set MeasureTheory Filter
namespace KS.Stability
/-- Fixed box, fixed right-shift shell and a single time-independent
probability law. All hypotheses are interval integrals of the input
field on the actual finite interval. -/
theorem local_interaction_far_rectangle (u : ℝ→ℝ→ℝ) {a b l h s T Q : ℝ}
    (ab : a≤b) (lh : l≤h) (sp : 0<s)
    (cu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ Icc l (h+2*s)))
    (mass : (∫ t in a..b,∫ x in l..h,(u t x)^2)≤T)
    (sample : ∀ t∈Icc a b,∀ x∈Icc l h,(∫ y in x+s..x+2*s,(u t y)^2)≤1)
    (inc : ∀ k∈Icc s (2*s),(∫ t in a..b,∫ x in l..h,(u t (x+k)-u t x)^4)≤Q) :
    (∫ t in a..b,∫ x in l..h,|u t x|^3)≤2*Real.sqrt s⁻¹*T+4*Real.sqrt T*Real.sqrt Q := by
  obtain ⟨U,cont,⟨A,ap,cap⟩,agree⟩ := local_interaction_box_extension u ab (by linarith only [lh,sp]) cu
  let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc l h))
  let π := volume.restrict (Ioc (0:ℝ) 1)
  let : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp⟩
  let : IsFiniteMeasure (volume.restrict (Ioc l h)) := ⟨by simp⟩
  let : IsFiniteMeasure μ := by dsimp only [μ]; infer_instance
  let : IsProbabilityMeasure π := ⟨by simp [π,Real.volume_Ioc]⟩
  let k := fun θ : ℝ => s+s*θ
  let X := fun z : ℝ×ℝ => U z.1 z.2
  let V := fun z : ℝ×ℝ => fun θ : ℝ => U z.1 (z.2+k θ)
  have ck : Continuous k := continuous_const.add (continuous_const.mul continuous_id)
  have cV : Continuous (Function.uncurry V) := cont.comp
    ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).add (ck.comp continuous_snd)))
  have ce (t : ℝ) : Continuous (U t) := cont.comp (continuous_const.prodMk continuous_id)
  have rect (f g : ℝ→ℝ→ℝ) (cf : Continuous (Function.uncurry f))
      (eq : ∀ t∈Icc a b,∀ x∈Icc l h,f t x=g t x) :
      (∫ z,f z.1 z.2 ∂μ)=∫ t in a..b,∫ x in l..h,g t x := by
    have H := (finite_HL_rectangle_integrals ab lh f cf.continuousOn).2.2.2
    change (∫ z,f z.1 z.2 ∂μ)=_ at H; rw [H]
    apply intervalIntegral.integral_congr; rw [uIcc_of_le ab]; intro t ht
    apply intervalIntegral.integral_congr; rw [uIcc_of_le lh]; exact eq t ht
  have same (t : ℝ) (ht : t∈Icc a b) (x : ℝ) (hx : x∈Icc l h) : U t x=u t x :=
    agree t ht x ⟨hx.1,by linarith only [hx.2,sp]⟩
  have cpow (f : ℝ→ℝ→ℝ) (cf : Continuous (Function.uncurry f)) (n : ℕ) :
      Continuous (Function.uncurry (fun t x => (f t x)^n)) := by
    convert cf.pow n using 1
    funext z; exact (Pi.pow_apply (Function.uncurry f) n z).symm
  have absc : Continuous (Function.uncurry (fun t x => |U t x|)) := cont.abs
  have m := rect (fun t x => (U t x)^2) (fun t x => (u t x)^2) (cpow U cont 2)
    (fun t ht x hx => congrArg (fun z : ℝ => z^2) (same t ht x hx))
  have cubic := rect (fun t x => |U t x|^3) (fun t x => |u t x|^3) (cpow _ absc 3)
    (fun t ht x hx => congrArg (fun z : ℝ => |z|^3) (same t ht x hx))
  have loc : ∀ᵐ z ∂μ,z∈Icc a b ×ˢ Icc l h := by
    dsimp only [μ]; rw [Measure.prod_restrict,←Measure.volume_eq_prod]
    exact (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono (fun z hz => ⟨mem_Icc_of_Ioc hz.1,mem_Icc_of_Ioc hz.2⟩)
  have amp : ∀ᵐ z ∂μ,|∫ θ,V z θ ∂π|≤Real.sqrt s⁻¹ := by
    filter_upwards [loc] with z hz
    have eq : (∫ y in z.2+s..z.2+2*s,(U z.1 y)^2)=∫ y in z.2+s..z.2+2*s,(u z.1 y)^2 := by
      apply intervalIntegral.integral_congr; rw [uIcc_of_le (by linarith only [sp])]; intro y hy
      change (U z.1 y)^2=(u z.1 y)^2
      rw [agree z.1 hz.1 y ⟨by linarith only [hz.2.1,hy.1,sp],by linarith only [hz.2.2,hy.2]⟩]
    have H := local_far_mean (U z.1) (ce _) z.2 sp (eq.le.trans (sample z.1 hz.1 z.2 hz.2))
    simpa only [V,k,π,add_assoc] using H
  have d : ∀ᵐ θ ∂π,(∫ z,(X z-V z θ)^4 ∂μ)≤Q := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with θ hθ
    have hk : k θ∈Icc s (2*s) := by
      dsimp [k]; exact ⟨by nlinarith only [mul_nonneg sp.le hθ.1.le],by nlinarith only [mul_le_mul_of_nonneg_left hθ.2 sp.le]⟩
    have cs : Continuous (fun z : ℝ×ℝ => U z.1 (z.2+k θ)) := cont.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))
    apply (rect (fun t x => (U t x-U t (x+k θ))^4) (fun t x => (u t (x+k θ)-u t x)^4) (cpow (fun t x => U t x-U t (x+k θ)) (cont.sub cs) 4) ?_).le.trans (inc (k θ) hk)
    intro t ht x hx
    rw [same t ht x hx,agree t ht (x+k θ) ⟨by linarith only [hx.1,hk.1,sp],by linarith only [hx.2,hk.2]⟩]; ring
  have H := local_interaction_cubic_kernel μ π X V cont.stronglyMeasurable cV.stronglyMeasurable ap (Real.sqrt_nonneg _)
    (fun z => ⟨cap _ _,fun _ => cap _ _⟩) (m.le.trans mass) amp d
  rwa [←cubic]
end KS.Stability
