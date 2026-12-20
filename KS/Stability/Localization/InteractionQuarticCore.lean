import KS.Stability.Localization.DissipationCore
open Set MeasureTheory Filter
namespace KS.Stability
/-- Fixed true spatial cutoff pays the unweighted inner quartic after
time integration on the same interval. -/
theorem local_interaction_quartic_core {a b l l' h' h : ℝ} (ab : a≤b) (ll : l≤l') (ih : l'≤h') (hh : h'≤h)
    (u : ℝ→ℝ→ℝ) (ψ : ℝ→ℝ) (cu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ Icc l h))
    (cp : Continuous ψ) (np : ∀ x,0≤ψ x) (core : ∀ x∈Icc l' h',1/16≤ψ x) :
    (∫ t in a..b,∫ x in l'..h',(u t x)^4)≤16*(∫ t in a..b,∫ x in l..h,ψ x*(u t x)^4) := by
  let v : ℝ→ℝ→ℝ := fun t x => (u t x)^4
  let w : ℝ→ℝ→ℝ := fun t x => ψ x*v t x
  have lh := ll.trans (ih.trans hh)
  have incl := Icc_subset_Icc ll hh
  have cv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ Icc l h) := cu.pow 4
  have cw : ContinuousOn (Function.uncurry w) (Icc a b ×ˢ Icc l h) := (cp.comp continuous_snd).continuousOn.mul cv
  have iv := local_box_time_integrable ab ih v (cv.mono (prod_mono Subset.rfl incl))
  have iw := local_box_time_integrable ab lh w cw
  have slices (t : ℝ) (ht : t∈Icc a b) : (∫ x in l'..h',v t x)≤16*(∫ x in l..h,w t x) := by
    have map : Continuous (fun x : ℝ => (t,x)) := continuous_const.prodMk continuous_id
    have loc : MapsTo (fun x : ℝ => (t,x)) (Icc l h) (Icc a b ×ˢ Icc l h) := fun x hx => ⟨ht,hx⟩
    have v' : ContinuousOn (v t) (Icc l h) := cv.comp map.continuousOn loc
    have w' : ContinuousOn (w t) (Icc l h) := cw.comp map.continuousOn loc
    have lower (x : ℝ) (hx : x∈Icc l' h') : v t x≤16*w t x := by
      have step := mul_le_mul_of_nonneg_right (core x hx) (show 0≤v t x by dsimp [v]; positivity)
      dsimp only [w]; linarith only [step]
    have first := intervalIntegral.integral_mono_on (μ:=volume) ih ((v'.mono incl).intervalIntegrable_of_Icc ih)
      (((w'.mono incl).intervalIntegrable_of_Icc ih).const_mul 16) lower
    have wide := intervalIntegral.integral_mono_interval (μ:=volume) (f:=w t) ll ih hh
      (Eventually.of_forall (fun x => mul_nonneg (np x) (show 0≤v t x by dsimp [v]; positivity))) (w'.intervalIntegrable_of_Icc lh)
    rw [intervalIntegral.integral_const_mul] at first
    exact first.trans (mul_le_mul_of_nonneg_left wide (by norm_num))
  have M := intervalIntegral.integral_mono_on (μ:=volume) ab iv (iw.const_mul 16) slices
  rwa [intervalIntegral.integral_const_mul] at M
end KS.Stability