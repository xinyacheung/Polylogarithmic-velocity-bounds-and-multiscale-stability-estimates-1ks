import KS.Stability.Localization.HeightSmoothedPhysicalSlots
import KS.Stability.Localization.TranslatedIntegralContinuity
open Set MeasureTheory Filter
namespace KS.Stability
theorem local_physical_smooth_height_continuity (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p epoch x₀ r L a b : ℝ) (ab : a≤b) (pos : ∀ t∈Icc a b,0<epoch+r^4*(L*t))
    (k : ℝ→ℝ) (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (sp : 0<s) (ss : 2*s<1/2)
    (ck : Continuous k) (supp : Function.support k⊆Ioo s (2*s))
    (density : ∀ f : ℝ→ℝ,(∫ h,f h ∂π)=∫ h,k h*f h) :
    let H := finiteProtectedHLSlowHeight φ hφ p epoch x₀ r L
    ContinuousOn (fun z : ℝ×ℝ => ∫ h,H z.1 (z.2+h) ∂π) (Icc a b ×ˢ Icc (-(1/2):ℝ) (1/2)) := by
  intro H
  let S := Icc a b ×ˢ Icc (-1:ℝ) 1
  let τ := fun z : ℝ×ℝ => epoch+r^4*(L*z.1)
  let x := fun z : ℝ×ℝ => x₀+r*(L*z.2)
  let f := fun z : ℝ×ℝ => (τ z,x z+p*(τ z-epoch))
  have ct : Continuous τ := by dsimp [τ]; fun_prop
  have cx : Continuous x := by dsimp [x]; fun_prop
  have cf : Continuous f := ct.prodMk (cx.add (continuous_const.mul (ct.sub continuous_const)))
  have cj := continuousOn_iteratedDeriv_globalHeightRepresentativeTime_joint φ hφ 0 (by decide)
  simp only [iteratedDeriv_zero] at cj
  have cm : MapsTo f S (Ioi (0:ℝ) ×ˢ (univ : Set ℝ)) := fun z hz => ⟨pos z.1 hz.1,mem_univ _⟩
  have V := Complex.continuous_re.comp_continuousOn (cj.comp cf.continuousOn cm)
  have he : ContinuousOn (Function.uncurry H) S :=
    continuousOn_const.mul (((continuousOn_const.mul V).sub (continuousOn_const.mul cx.continuousOn)).sub
      ((continuousOn_const.mul (ct.continuousOn.sub continuousOn_const)).div_const 2))
  have c := local_translated_integral_continuity a b (-1) 1 ab (by norm_num) H k ck he
  apply (c.mono (show Icc a b ×ˢ Icc (-(1/2):ℝ) (1/2)⊆Icc a b ×ˢ Set.univ from fun z hz => ⟨hz.1,mem_univ _⟩)).congr
  intro z hz
  exact local_kernel_probability_slice k π s z.2 sp ss hz.2 supp density (H z.1)
end KS.Stability