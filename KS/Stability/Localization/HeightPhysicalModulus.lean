import KS.Stability.Localization.HeightAverageSpace
import KS.Stability.Localization.HeightAverageTime
import KS.Stability.Localization.TranslatedKernel
open Set MeasureTheory SchwartzMap Filter
namespace KS.Stability
/-- Each positive radius is fixed before the physical initial data and
the receiver. Shrinking it yields equicontinuity up to the last time. -/
theorem local_height_physical_modulus (s : ℝ) (sp : 0<s) (ss : 2*s<1/2) :
    ∃ D : ℝ,0≤D ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p epoch x₀ r L a b M c : ℝ),0<L → a≤b → (∀ t∈Icc a b,0<epoch+r^4*(L*t)) →
    |(L^3)⁻¹|≤1 → |r^2/L|≤1 → c∈Icc (-(1/2):ℝ) (1/2) →
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    let H := finiteProtectedHLSlowHeight φ hφ p epoch x₀ r L
    (∀ t∈Icc a b,(∫ y in (-1:ℝ)..1,(U t y)^2)≤M) →
    |H b c-H a c|≤2*Real.sqrt (2*s)*Real.sqrt M+(b-a)*(3*D*(2+M)) := by
  obtain ⟨k,π,_,inst,_,ck,_,supp,ps,density,_⟩ := local_smooth_band_kernel s sp
  let := inst
  obtain ⟨D,hd,J⟩ := local_translated_kernel k s sp ss ck supp
  refine ⟨D,hd,?_⟩
  intro φ hφ p epoch x₀ r L a b M c lp ab pos nv et hc U H mass
  let S := fun t => ∫ y in (-1:ℝ)..1,k (y-c)*H t y
  have E (t : ℝ) (ht : t∈Icc a b) : |S t-H t c|≤Real.sqrt (2*s)*Real.sqrt M :=
    local_height_average_space k π s c sp ss hc supp ps density φ hφ p epoch x₀ r L t lp (pos t ht) M (mass t ht)
  let K := fun i y => iteratedDeriv i k (y-c)
  have hy := J c hc
  have T := local_height_average_time φ hφ p epoch x₀ r L a b lp ab pos K
    (fun i hi => hy.1 i (by omega)) (fun i hi y _ => hy.2.2.1 i (by omega) y)
    (fun i hi => hy.2.2.2 i (by omega)) D M hd (fun i hi => hy.2.1 i (by omega)) nv et mass
  have integr (t : ℝ) (ht : t∈Icc a b) : IntervalIntegrable (fun y => k (y-c)*H t y) volume (-1) 1 :=
    ((ck.continuous.comp (continuous_id.sub continuous_const)).mul
      (continuous_iff_continuousAt.mpr fun y => (hasDerivAt_finiteProtectedHLSlowHeight_space φ hφ
        (p:=p) (x₀:=x₀) lp (pos t ht) y).continuousAt)).intervalIntegrable _ _
  have ha : a∈Icc a b := ⟨le_rfl,ab⟩
  have hb : b∈Icc a b := ⟨ab,le_rfl⟩
  simp only [K,iteratedDeriv_zero] at T
  rw [intervalIntegral.integral_sub (integr b hb) (integr a ha)] at T
  change |S b-S a|≤_ at T
  have X := abs_sub_le (H b c) (S b) (H a c)
  have Y := abs_sub_le (S b) (S a) (H a c)
  rw [abs_sub_comm (H b c) (S b)] at X
  linarith only [X,Y,E a ha,E b hb,T]
end KS.Stability
