import KS.Stability.Localization.HeightSmoothedPhysicalSlots
import KS.Stability.Localization.TranslatedIntegralContinuity
open Set MeasureTheory Filter
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- A single continuous representative for the true weak-in-time jet.
Its values on the closed receiver are specified by actual KS flux. -/
theorem local_physical_continuous_time_slot (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p epoch x₀ r L a b : ℝ) (ab : a≤b) (lp : 0<L) (pos : ∀ t∈Icc a b,0<epoch+r^4*(L*t))
    (k : ℝ→ℝ) (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (sp : 0<s) (ss : 2*s<1/2)
    (ck : ContDiff ℝ 4 k) (supp : Function.support k⊆Ioo s (2*s))
    (density : ∀ f : ℝ→ℝ,(∫ h,f h ∂π)=∫ h,k h*f h) :
    let _U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    let H := finiteProtectedHLSlowHeight φ hφ p epoch x₀ r L
    let S := fun t c => ∫ h,H t (c+h) ∂π
    ∃ T : ℝ→ℝ→ℝ,ContinuousOn (Function.uncurry T) (Icc a b ×ˢ Set.univ) ∧
      ∀ t∈Ioo a b,∀ c∈Icc (-(1/2):ℝ) (1/2),HasDerivAt (fun v => S v c) (T t c) t := by
  intro U H S
  let I := Icc (-1:ℝ) 1
  have C : ContinuousOn (Function.uncurry U) (Icc a b ×ˢ I) := by
    simpa only [Function.uncurry_def,iteratedDeriv_zero] using finite_HL_joint_slow_jet φ hφ (p:=p) (x₀:=x₀) (l:=(-1:ℝ)) (h:=1) pos 0 (by decide)
  let A := fun y => (L^3)⁻¹*iteratedDeriv 3 k y+(r^2/L)*iteratedDeriv 1 k y
  have ca : Continuous A := (continuous_const.mul (ck.continuous_iteratedDeriv 3 (by norm_num))).add
    (continuous_const.mul (ck.continuous_iteratedDeriv 1 (by norm_num)))
  let T := fun t c => -(∫ y in (-1:ℝ)..1,k (y-c)*(U t y)^2)/2 + ∫ y in (-1:ℝ)..1,A (y-c)*U t y
  have h1 := local_translated_integral_continuity a b (-1) 1 ab (by norm_num) (fun t y => (U t y)^2) k ck.continuous (by apply (C.pow 2).congr; intro z _; exact (Pi.pow_apply (Function.uncurry U) 2 z).symm)
  have h2 := local_translated_integral_continuity a b (-1) 1 ab (by norm_num) U A ca C
  refine ⟨T,(h1.neg.div_const 2).add h2,?_⟩
  intro t ht c hc
  obtain ⟨_,_,J⟩ := local_translated_kernel k s sp ss ck supp
  have K := J c hc
  let g := fun i y => iteratedDeriv i k (y-c)
  have jet := local_height_smoothed_time_jet φ hφ p epoch x₀ r L a b lp ab pos g
    (fun i hi => K.1 i (by omega)) (fun i hi y _ => K.2.2.1 i (by omega) y) (fun i hi => K.2.2.2 i (by omega)) t ht
  have cu : Continuous (U t) := (finiteProtectedHLSlowVelocity_space_smooth φ hφ (p:=p) (x₀:=x₀) (pos t (mem_Icc_of_Ioo ht))).continuous
  have k0 : Continuous (fun y => k (y-c)) := ck.continuous.comp (continuous_id.sub continuous_const)
  have ka : Continuous (fun y => A (y-c)) := ca.comp (continuous_id.sub continuous_const)
  simp only [g,iteratedDeriv_zero] at jet
  rw [intervalIntegral.integral_add (f:=fun y => -k (y-c)*(U t y)^2/2) (g:=fun y => A (y-c)*U t y)
    ((k0.neg.mul (cu.pow 2)).div_const 2 |>.intervalIntegrable ..) ((ka.mul cu).intervalIntegrable ..),
    intervalIntegral.integral_div] at jet
  simp only [neg_mul,intervalIntegral.integral_neg] at jet
  apply jet.congr_of_eventuallyEq
  exact Eventually.of_forall fun z => local_kernel_probability_slice k π s c sp ss hc supp density (H z)

end KS.Stability
