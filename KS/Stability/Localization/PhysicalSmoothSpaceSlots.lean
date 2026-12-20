import KS.Stability.Localization.HeightSmoothedPhysicalSlots
import KS.Stability.Localization.TranslatedIntegralContinuity
open Set MeasureTheory Filter
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- The higher spatial jets of the actual smoothed potential are true
translated velocity jets. Each is jointly continuous on the closed receiver. -/
theorem local_physical_smooth_space_slots (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p epoch x₀ r L a b : ℝ) (ab : a≤b) (lp : 0<L) (pos : ∀ t∈Icc a b,0<epoch+r^4*(L*t))
    (k : ℝ→ℝ) (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (sp : 0<s) (ss : 2*s<1/2)
    (ck : Continuous k) (supp : Function.support k⊆Ioo s (2*s)) (ps : ∀ᵐ h ∂π,h∈Ioo s (2*s))
    (density : ∀ f : ℝ→ℝ,(∫ h,f h ∂π)=∫ h,k h*f h) :
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    let H := finiteProtectedHLSlowHeight φ hφ p epoch x₀ r L
    let S := fun t c => ∫ h,H t (c+h) ∂π
    let G := fun n t c => ∫ h,iteratedDeriv n (U t) (c+h) ∂π
    let R := Icc a b ×ˢ Icc (-(1/2):ℝ) (1/2)
    (∀ n≤3,ContinuousOn (Function.uncurry (G n)) R) ∧
    (∀ t∈Icc a b,∀ c,HasDerivAt (S t) (G 0 t c) c) ∧
    (∀ i<3,∀ t∈Icc a b,∀ c,HasDerivAt (G i t) (G (i+1) t c) c) := by
  intro U H S G R
  have smooth (t : ℝ) (ht : t∈Icc a b) : ContDiff ℝ 4 (U t) := finiteProtectedHLSlowVelocity_space_smooth φ hφ (p:=p) (x₀:=x₀) (pos t ht)
  refine ⟨?_,?_,?_⟩
  · intro n hn
    let g := fun t => iteratedDeriv n (U t)
    have C := finite_HL_joint_slow_jet φ hφ (p:=p) (x₀:=x₀) (l:=(-1:ℝ)) (h:=1) pos n (by omega)
    have T := local_translated_integral_continuity a b (-1) 1 ab (by norm_num) g k ck C
    apply (T.mono (show R⊆Icc a b ×ˢ Set.univ from fun z hz => ⟨hz.1,Set.mem_univ _⟩)).congr
    intro z hz
    exact local_kernel_probability_slice k π s z.2 sp ss hz.2 supp density (g z.1)
  · intro t ht c
    simpa only [G,iteratedDeriv_zero] using local_probability_translate_jet π s (2*s)
      (ps.mono fun _ => mem_Icc_of_Ioo) (H t) (U t) (smooth t ht).continuous
      (fun x => hasDerivAt_finiteProtectedHLSlowHeight_space φ hφ lp (pos t ht) x) c
  · intro i hi t ht c
    apply local_probability_translate_jet π s (2*s) (ps.mono fun _ => mem_Icc_of_Ioo)
    · exact (smooth t ht).continuous_iteratedDeriv (i+1) (by exact_mod_cast (show i+1≤4 by omega))
    · intro y
      simpa only [iteratedDeriv_succ] using ((smooth t ht).differentiable_iteratedDeriv i (by exact_mod_cast (show i<4 by omega)) y).hasDerivAt
end KS.Stability