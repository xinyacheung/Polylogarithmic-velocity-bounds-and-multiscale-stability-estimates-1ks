import KS.Stability.Localization.HeightSpaceMass
import KS.Stability.Localization.KernelProbabilitySlice
open Set MeasureTheory SchwartzMap Filter
namespace KS.Stability
theorem local_height_average_space (k : ℝ → ℝ) (π : Measure ℝ) [IsProbabilityMeasure π]
    (s c : ℝ) (sp : 0<s) (ss : 2*s<1/2) (hc : c∈Icc (-(1/2):ℝ) (1/2))
    (supp : Function.support k⊆Ioo s (2*s)) (supportπ : ∀ᵐ h ∂π,h∈Ioo s (2*s))
    (density : ∀ f : ℝ → ℝ,(∫ h,f h ∂π)=∫ h,k h*f h)
    (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p epoch x₀ r L t : ℝ) (lp : 0<L) (pos : 0<epoch+r^4*(L*t)) (M : ℝ) :
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L t
    let H := finiteProtectedHLSlowHeight φ hφ p epoch x₀ r L t
    (∫ y in (-1:ℝ)..1,(U y)^2)≤M →
    |(∫ y in (-1:ℝ)..1,k (y-c)*H y)-H c|≤Real.sqrt (2*s)*Real.sqrt M := by
  intro U H mass
  have C : Continuous H := continuous_iff_continuousAt.mpr fun y =>
    (hasDerivAt_finiteProtectedHLSlowHeight_space φ hφ (p:=p) (x₀:=x₀) lp pos y).continuousAt
  let g := fun h => H (c+h)-H c
  have G : Continuous g := (C.comp (continuous_const.add continuous_id)).sub continuous_const
  have bound : ∀ᵐ h ∂π,|g h|≤Real.sqrt (2*s)*Real.sqrt M := supportπ.mono fun h hh => by
    have hc' : c∈Icc (-1:ℝ) 1 := ⟨by linarith only [hc.1],by linarith only [hc.2]⟩
    have hh' : c+h∈Icc (-1:ℝ) 1 := ⟨by linarith only [hc.1,hh.1,sp],by linarith only [hc.2,hh.2,ss]⟩
    have m := local_height_space_mass φ hφ p epoch x₀ r L t lp pos (c+h) hh' c hc'
    rw [add_sub_cancel_left,abs_of_pos (sp.trans hh.1)] at m
    exact m.trans (mul_le_mul (Real.sqrt_le_sqrt hh.2.le) (Real.sqrt_le_sqrt mass) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have gi : Integrable g π := memLp_one_iff_integrable.mp (MemLp.of_bound G.aestronglyMeasurable _ bound)
  have i : Integrable (fun h => H (c+h)) π := by
    apply (gi.add (integrable_const (H c))).congr
    exact Eventually.of_forall fun h => sub_add_cancel (H (c+h)) (H c)
  rw [←local_kernel_probability_slice k π s c sp ss hc supp density H]
  have eq : (∫ h,g h ∂π)=(∫ h,H (c+h) ∂π)-H c := by simp [g,integral_sub i (integrable_const _)]
  rw [←eq]
  calc _≤∫ h,|g h| ∂π := abs_integral_le_integral_abs
       _≤∫ _ : ℝ,Real.sqrt (2*s)*Real.sqrt M ∂π := integral_mono_ae gi.abs (integrable_const _) bound
       _=_ := by simp
end KS.Stability