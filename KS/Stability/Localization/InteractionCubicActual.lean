import KS.Stability.Localization.InteractionFarRectangle
import KS.Stability.Localization.DissipationCore
import KS.Stability.Localization.InteractionCubicScale
import KS.Stability.Localization.InteractionJointShift
open Set MeasureTheory Filter SchwartzMap
namespace KS.Stability
/-- Fixed-center true natural KS version of the cubic-to-increment
bound, using only the shell of shifts [B/32,B/16]. -/
theorem local_interaction_cubic_actual (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p epoch x₀ r a b c B S : ℝ) (ab : a≤b) (bp : 0<B) (sp : 0≤S) (history : b-a≤B^(3/2:ℝ))
    (positive : ∀ t∈Icc a b,0<epoch+r^4*t) :
    let U := physicalKSNormalizedVelocity φ hφ p epoch x₀ r
    (∀ t∈Icc a b,∀ z∈Icc (c-B) (c+B),(∫ x in z-B..z+B,(U t x)^2)≤1) →
    (∀ k∈Icc (B/32) (B/16),(∫ t in a..b,∫ x in c-B..c+B,(U t (x+k)-U t x)^4)/Real.sqrt k≤S) →
    B⁻¹*(∫ t in a..b,∫ x in c-B..c+B,|U t x|^3)≤12+4*Real.sqrt S := by
  intro U mass shift
  let s := B/32
  have ps : 0<s := by dsimp [s]; positivity
  have lh : c-B≤c+B := by linarith only [bp]
  have cont (l h : ℝ) : ContinuousOn (Function.uncurry U) (Icc a b ×ˢ Icc l h) := by
    have H := finite_HL_joint_slow_jet φ hφ (p:=p) (x₀:=x₀) (L:=1) (r:=r) (l:=l) (h:=h)
      (fun t ht => by simpa only [one_mul] using positive t ht) 0 (by decide)
    simpa only [U,finiteProtectedHLSlowVelocity,one_mul,iteratedDeriv_zero,Function.uncurry_def] using H
  have cm : IntervalIntegrable (fun t => ∫ x in c-B..c+B,(U t x)^2) volume a b :=
    local_box_time_integrable ab lh (fun t x => (U t x)^2) (by
      apply ((cont _ _).pow 2).congr; intro z _; rfl)
  have center : c∈Icc (c-B) (c+B) := ⟨by linarith only [bp],by linarith only [bp]⟩
  have m := intervalIntegral.integral_mono_on (μ:=volume) ab cm (intervalIntegrable_const (c:=(1:ℝ))) (fun t ht => mass t ht c center)
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_one] at m
  have sample (t : ℝ) (ht : t∈Icc a b) (x : ℝ) (hx : x∈Icc (c-B) (c+B)) : (∫ y in x+s..x+2*s,(U t y)^2)≤1 := by
    have smooth : Continuous (U t) := (physicalKSNormalizedVelocity_space_smooth φ hφ (positive t ht)).continuous
    apply (intervalIntegral.integral_mono_interval (μ:=volume) (f:=fun y => (U t y)^2) (by linarith only [bp,ps] : x-B≤x+s)
      (by linarith only [ps]) (by dsimp only [s]; linarith only [bp] : x+2*s≤x+B)
      (Eventually.of_forall fun _ => sq_nonneg _) ((smooth.pow 2).intervalIntegrable _ _)).trans (mass t ht x hx)
  have inc (k : ℝ) (hk : k∈Icc s (2*s)) : (∫ t in a..b,∫ x in c-B..c+B,(U t (x+k)-U t x)^4)≤Real.sqrt B*S := by
    have H := shift k ⟨hk.1,by dsimp only [s] at hk; linarith only [hk.2]⟩
    have root := Real.sqrt_pos.mpr (ps.trans_le hk.1)
    have kb : k≤B := by dsimp only [s] at hk; linarith only [hk.2,bp]
    exact ((div_le_iff₀ root).mp H).trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt kb) sp).trans_eq (mul_comm ..))
  have raw := local_interaction_far_rectangle U ab lh ps (cont _ _) m sample inc
  exact local_interaction_cubic_scale bp (sub_nonneg.mpr ab) sp history raw
end KS.Stability