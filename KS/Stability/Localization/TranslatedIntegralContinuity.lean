import KS.Stability.Localization.HeightSmoothedTimeJet
open Set MeasureTheory
namespace KS.Stability
/-- Moving spatial kernels on a fixed integration interval give jointly
continuous time slots right up to the ends of the physical receiver. -/
theorem local_translated_integral_continuity (a b l h : ℝ) (ab : a≤b) (lh : l≤h)
    (u : ℝ→ℝ→ℝ) (k : ℝ→ℝ) (ck : Continuous k)
    (cu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ Icc l h)) :
    ContinuousOn (fun z : ℝ×ℝ => ∫ y in l..h,k (y-z.2)*u z.1 y) (Icc a b ×ˢ Set.univ) := by
  obtain ⟨U,cU,_,eq⟩ := local_interaction_box_extension u ab lh cu
  let G := fun z : ℝ×ℝ => fun y : ℝ => k (y-z.2)*U z.1 y
  have C : Continuous (Function.uncurry G) :=
    (ck.comp (continuous_snd.sub (continuous_snd.comp continuous_fst))).mul
      (cU.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  have J := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) C l h
  apply J.continuousOn.congr
  intro z hz
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le lh] at hy
  exact congrArg (fun v : ℝ => k (y-z.2)*v) (eq z.1 hz.1 y hy).symm
end KS.Stability