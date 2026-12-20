import KS.Stability.FiniteIntervals.HLTrueTranslatedRay
import KS.Stability.Estimates.GapWeakMaterial
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
set_option maxHeartbeats 850000
private theorem integrate_ray {a b k : ℝ} (hab : a≤b) (H D e : ℝ → ℝ)
    (cd : ContinuousOn D (Icc a b)) (ce : ContinuousOn e (Icc a b))
    (hD : ∀ t∈Icc a b,HasDerivAt H (D t) t) (h : ∀ t∈Icc a b,D t≤k+e t) :
    H b-H a≤(b-a)*k+∫ t in a..b,e t := by
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := H) (f' := D)
    (fun t ht => hD t (by rwa [uIcc_of_le hab] at ht)) (cd.intervalIntegrable_of_Icc hab)
  have I := intervalIntegral.integral_mono_on hab (cd.intervalIntegrable_of_Icc hab)
    ((continuousOn_const.add ce).intervalIntegrable_of_Icc hab : IntervalIntegrable (fun t => k+e t) volume a b) h
  rw [eq,intervalIntegral.integral_add intervalIntegrable_const (ce.intervalIntegrable_of_Icc hab),
    intervalIntegral.integral_const,smul_eq_mul] at I
  exact I

/-- Fixed physical translated ray before any kernel averaging. The error
is exactly the signed linear residual on this same finite path. -/
theorem finite_HL_ray_segment (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p s x₀ r L a t₀ t₁ y v : ℝ) (hL : 0<L) (h₀ : a<t₀) (h₁ : t₀≤t₁) (hs : 0<s+r^4*(L*a)) :
    let x := fun t => y+v*(t-t₀)
    let e := fun t => r^6*physicalKSHeightLinearTerm φ hφ (s+r^4*(L*t))
      (x₀+r*(L*x t)+p*((s+r^4*(L*t))-s))
    finiteProtectedHLSlowHeight φ hφ p s x₀ r L t₁ (x t₁)-
      finiteProtectedHLSlowHeight φ hφ p s x₀ r L t₀ y ≤
        (t₁-t₀)*(v^2/2)+∫ t in t₀..t₁,e t := by
  intro x e
  let pair := fun t : ℝ => (s+r^4*(L*t),x₀+r*(L*x t)+p*((s+r^4*(L*t))-s))
  let U := fun t => finiteProtectedHLSlowVelocity φ hφ p s x₀ r L t (x t)
  let H := fun t => finiteProtectedHLSlowHeight φ hφ p s x₀ r L t (x t)
  have cp : Continuous pair := by dsimp [pair,x]; fun_prop
  have pos (t : ℝ) (ht : t∈Icc t₀ t₁) : 0<s+r^4*(L*t) := by
    apply hs.trans_le; gcongr; exact (h₀.trans_le ht.1).le
  have hp : MapsTo pair (Icc t₀ t₁) (Ioi 0 ×ˢ (univ : Set ℝ)) :=
    fun t ht => ⟨pos t ht,mem_univ _⟩
  have herr := (physicalKSHeightLinearTerm_continuousOn_positive φ hφ).comp (f := pair) cp.continuousOn hp
  have ce : ContinuousOn e (Icc t₀ t₁) := by
    exact (continuousOn_const (c := r^6)).mul herr
  have cu : ContinuousOn U (Icc t₀ t₁) := by
    have hc := (physicalKS_slope_joint_jet φ hφ 0 (by decide)).comp cp.continuousOn hp
    simp only [iteratedDeriv_zero] at hc
    change ContinuousOn (fun t => r^3*(physicalKSHeightSlope φ hφ (pair t).1 (pair t).2-p)) _
    exact (continuousOn_const (c := r^3)).mul (hc.sub (continuousOn_const (c := p)))
  let D := fun t => v^2/2-(U t-v)^2/2+e t
  have cd : ContinuousOn D (Icc t₀ t₁) :=
    ((continuousOn_const (c := v^2/2)).sub (((cu.sub (continuousOn_const (c := v))).pow 2).div_const 2)).add ce
  have hD (t : ℝ) (ht : t∈Icc t₀ t₁) : HasDerivAt H (D t) t := by
    have hr := finite_HL_true_translated_ray φ hφ p s x₀ r L a t (x t) v hL (h₀.trans_le ht.1) hs
    have he := finiteProtectedHLSlowHeight_linear_residual φ hφ (p := p) (x₀ := x₀) hL (pos t ht) (x t)
    have path (z : ℝ) : x t+v*(z-t)=x z := by dsimp [x]; ring
    simp only [path] at hr
    apply hr.congr_deriv
    let V := finiteProtectedHLSlowVelocity φ hφ p s x₀ r L t
    change -(L^3)⁻¹*iteratedDeriv 3 V (x t)-(r^2/L)*deriv V (x t)=e t at he
    change v^2/2-(V (x t)-v)^2/2-(L^3)⁻¹*iteratedDeriv 3 V (x t)-(r^2/L)*deriv V (x t)=
      v^2/2-(V (x t)-v)^2/2+e t
    rw [←he]; ring
  have I := integrate_ray (k := v^2/2) h₁ H D e cd ce hD (fun t _ => by
    change v^2/2-(U t-v)^2/2+e t≤v^2/2+e t
    linarith only [sq_nonneg (U t-v)])
  change finiteProtectedHLSlowHeight φ hφ p s x₀ r L t₁ (x t₁)-
    finiteProtectedHLSlowHeight φ hφ p s x₀ r L t₀ (x t₀)≤_ at I
  simpa only [x,sub_self,mul_zero,add_zero] using I
end KS.Stability