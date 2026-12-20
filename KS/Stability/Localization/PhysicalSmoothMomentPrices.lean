import KS.Stability.Localization.PhysicalSquareMollificationError
import KS.Stability.Localization.KernelProbabilitySlice
import KS.Stability.Localization.StrongFourthMassPrice
open Set MeasureTheory Filter
open scoped Topology
namespace KS.Stability
/-- Both true kernel moments are compared on the identical physical
receiver. The only fourth-mass price is paid by the strong limit. -/
theorem local_physical_smooth_moment_prices (a b s Q : ℝ) (ab : a≤b) (sp : 0<s) (ss : 2*s<1/2)
    (u : ℝ→ℝ→ℝ) (w : ℝ×ℝ→ℝ)
    (cu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ Icc (-1:ℝ) 1))
    (k : ℝ→ℝ) (π : Measure ℝ) [IsProbabilityMeasure π] (supp : Function.support k⊆Ioo s (2*s))
    (ps : ∀ᵐ h ∂π,h∈Ioo s (2*s)) (den : ∀ f : ℝ→ℝ,(∫ h,f h ∂π)=∫ h,k h*f h)
    (inc : ∀ h∈Icc s (2*s),(∫ t in a..b,∫ x in (-(1/2):ℝ)..1/2,(u t (x+h)-u t x)^4)≤Q) :
    let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (-(1/2):ℝ) (1/2)))
    let U := Function.uncurry u
    let V := fun z : ℝ×ℝ => ∫ h,u z.1 (z.2+h) ∂π
    let m := fun z : ℝ×ℝ => ∫ h,(u z.1 (z.2+h))^2 ∂π
    let A := 8*((∫ z,(w z)^4 ∂μ)+∫ z,(U z-w z)^4 ∂μ)
    Integrable (fun z => (w z)^4) μ → Integrable (fun z => (U z-w z)^4) μ →
      (∫ z,(V z-U z)^4 ∂μ)≤Q ∧
      (∫ z,(m z-(U z)^2)^2 ∂μ)≤Real.sqrt Q*Real.sqrt (128*A+8*Q) := by
  intro μ U V m A wi di
  let R := Icc a b ×ˢ Icc (-(1/2):ℝ) (1/2)
  have ae : ∀ᵐ z ∂μ,z∈R := by
    dsimp only [μ]; rw [Measure.prod_restrict]
    exact (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono fun z hz => ⟨mem_Icc_of_Ioc hz.1,mem_Icc_of_Ioc hz.2⟩
  have sm : AEStronglyMeasurable U μ := by
    obtain ⟨v,cv,_,agree⟩ := local_interaction_box_extension u ab (by norm_num : (-1:ℝ)≤1) cu
    apply cv.aestronglyMeasurable.congr
    exact ae.mono fun z hz => agree z.1 hz.1 z.2 ⟨by linarith only [hz.2.1],by linarith only [hz.2.2]⟩
  obtain ⟨ui,bd⟩ := local_strong_fourth_mass_price μ U w sm wi di
  have mass : (∫ t in a..b,∫ x in (-(1/2):ℝ)..1/2,(u t x)^4)≤A := by
    rw [integral_prod _ ui] at bd
    simpa only [A,μ,U,Function.uncurry_def,intervalIntegral.integral_of_le ab,
      intervalIntegral.integral_of_le (by norm_num : (-(1/2):ℝ)≤1/2)] using bd
  have X := local_physical_mollification_error u a b s Q ab sp ss cu k π supp ps den inc
  have Y := local_physical_square_mollification_error u a b s Q A ab sp ss cu k π supp ps den inc mass
  constructor
  · apply le_trans (le_of_eq (integral_congr_ae (ae.mono fun z hz => ?_))) X
    dsimp only [U,V,Function.uncurry_def]
    rw [local_kernel_probability_slice k π s z.2 sp ss hz.2 supp den (u z.1)]
    ring
  · apply le_trans (le_of_eq (integral_congr_ae (ae.mono fun z hz => ?_))) Y
    dsimp only [U,m,Function.uncurry_def]
    rw [local_kernel_probability_slice k π s z.2 sp ss hz.2 supp den (fun y => (u z.1 y)^2)]
    ring
end KS.Stability