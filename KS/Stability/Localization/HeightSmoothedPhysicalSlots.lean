import KS.Stability.Localization.ProbabilityTranslateJet
import KS.Stability.Localization.TranslatedKernel
import KS.Stability.Localization.KernelProbabilitySlice
import KS.Stability.Localization.FixedKernelSpatialPair
open Set MeasureTheory SchwartzMap Filter
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- The two jets of the identical smoothed physical height. The
first spatial jet is the averaged velocity; the true time jet differs
from minus the averaged square by an explicitly vanishing linear term. -/
theorem local_height_smoothed_physical_slots (k : ℝ→ℝ) (π : Measure ℝ) [IsProbabilityMeasure π]
    (s : ℝ) (sp : 0<s) (ss : 2*s<1/2) (ck : ContDiff ℝ 4 k) (supp : Function.support k⊆Ioo s (2*s))
    (ps : ∀ᵐ h ∂π,h∈Ioo s (2*s)) (density : ∀ f : ℝ → ℝ,(∫ h,f h ∂π)=∫ h,k h*f h) :
    ∃ D : ℝ,0≤D ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch x₀ r L a b M c t : ℝ),
    0<L → (∀ t∈Icc a b,0<epoch+r^4*(L*t)) → t∈Ioo a b → c∈Icc (-(1/2):ℝ) (1/2) →
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    let H := finiteProtectedHLSlowHeight φ hφ p epoch x₀ r L
    let S := fun t c => ∫ h,H t (c+h) ∂π
    let u := ∫ h,U t (c+h) ∂π
    let m := ∫ h,(U t (c+h))^2 ∂π
    (∫ y in (-1:ℝ)..1,(U t y)^2)≤M →
    HasDerivAt (S t) u c ∧ ∃ q : ℝ,HasDerivAt (fun v => S v c) q t ∧
      |q+m/2|≤(|(L^3)⁻¹|+|r^2/L|)*D*(2+M) := by
  obtain ⟨D,hd,J⟩ := local_translated_kernel k s sp ss ck supp
  refine ⟨D,hd,?_⟩
  intro φ hφ p epoch x₀ r L a b M c t lp pos ht hc U H S u m mass
  have P := pos t (mem_Icc_of_Ioo ht)
  have cu : Continuous (U t) := (finiteProtectedHLSlowVelocity_space_smooth φ hφ (p:=p) (x₀:=x₀) P).continuous
  refine ⟨local_probability_translate_jet π s (2*s) (ps.mono fun _ => mem_Icc_of_Ioo) (H t) (U t) cu
    (fun y => hasDerivAt_finiteProtectedHLSlowHeight_space φ hφ lp P y) c,?_⟩
  let K := fun i y => iteratedDeriv i k (y-c)
  have hy := J c hc
  have T := local_height_smoothed_time_jet φ hφ p epoch x₀ r L a b lp (ht.1.trans ht.2).le pos K
    (fun i hi => hy.1 i (by omega)) (fun i hi y _ => hy.2.2.1 i (by omega) y) (fun i hi => hy.2.2.2 i (by omega)) t ht
  let A := fun y => (L^3)⁻¹*K 3 y+(r^2/L)*K 1 y
  let Q := fun y => -(K 0 y*(U t y)^2)/2+A y*U t y
  refine ⟨∫ y in (-1:ℝ)..1,Q y,?_,?_⟩
  · have eq (z : ℝ) : S z c=∫ y in (-1:ℝ)..1,K 0 y*H z y := by
      simpa only [K,iteratedDeriv_zero] using local_kernel_probability_slice k π s c sp ss hc supp density (H z)
    apply (show HasDerivAt (fun v => ∫ y in (-1:ℝ)..1,K 0 y*H v y) (∫ y in (-1:ℝ)..1,Q y) t from by
      simpa only [Q,A,neg_mul] using T).congr_of_eventuallyEq
    exact Eventually.of_forall eq
  · have mE : m=(∫ y in (-1:ℝ)..1,K 0 y*(U t y)^2) := by
      simpa only [K,iteratedDeriv_zero] using local_kernel_probability_slice k π s c sp ss hc supp density (fun y => (U t y)^2)
    have ca : Continuous A := (continuous_const.mul (hy.1 3 (by decide))).add (continuous_const.mul (hy.1 1 (by decide)))
    have cq := (hy.1 0 (by decide)).mul (cu.pow 2)
    have cost : 0≤(|(L^3)⁻¹|+|r^2/L|)*D := by positivity
    have pay := local_fixed_kernel_spatial_pair (U t) A (fun _ => 0) _ M cu.continuousOn ca continuous_const cost
      (fun z hz => by
        dsimp only [A]; rw [sub_zero,add_mul]
        apply (abs_add_le ..).trans
        simp only [abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hy.2.1 3 (by decide) z hz) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hy.2.1 1 (by decide) z hz) (abs_nonneg _))) mass
    dsimp only [Q]; rw [mE,intervalIntegral.integral_add (f:=fun y => -(K 0 y*(U t y)^2)/2) (g:=fun y => A y*U t y) (cq.neg.div_const 2 |>.intervalIntegrable ..)
      (ca.mul cu |>.intervalIntegrable ..),intervalIntegral.integral_div,intervalIntegral.integral_neg]
    rw [neg_div,show ∀ a b : ℝ,-a+b+a=b by intros; ring]
    simpa only [zero_mul,intervalIntegral.integral_zero,sub_zero] using pay
end KS.Stability