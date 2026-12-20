import KS.Stability.FiniteIntervals.HLTrueRaySegment
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
set_option maxHeartbeats 850000
/-- Exact finite true height balance on a moving ray. Its velocity square
is retained, exposing the local mass consumed by the first shallow step. -/
theorem finite_HL_mass_ray (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p s x₀ r L a t₀ t₁ y v : ℝ) (hL : 0<L) (h₀ : a<t₀) (h₁ : t₀≤t₁) (hs : 0<s+r^4*(L*a)) :
    let x := fun t => y+v*(t-t₀)
    let e := fun t => r^6*physicalKSHeightLinearTerm φ hφ (s+r^4*(L*t))
      (x₀+r*(L*x t)+p*((s+r^4*(L*t))-s))
    finiteProtectedHLSlowHeight φ hφ p s x₀ r L t₁ (x t₁)-
      finiteProtectedHLSlowHeight φ hφ p s x₀ r L t₀ y =
        (t₁-t₀)*(v^2/2)-(∫ t in t₀..t₁, (finiteProtectedHLSlowVelocity φ hφ p s x₀ r L t (x t)-v)^2)/2+∫ t in t₀..t₁,e t := by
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
  have I := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := H) (f' := D)
    (fun t ht => hD t (by rwa [uIcc_of_le h₁] at ht)) (cd.intervalIntegrable_of_Icc h₁)
  have cq : ContinuousOn (fun t => (U t-v)^2) (Icc t₀ t₁) := (cu.sub continuousOn_const).pow 2
  have intsq : IntervalIntegrable (fun t => (U t-v)^2) volume t₀ t₁ := cq.intervalIntegrable_of_Icc h₁
  dsimp only [D] at I
  rw [intervalIntegral.integral_add ((intervalIntegrable_const.sub (intsq.div_const 2))) (ce.intervalIntegrable_of_Icc h₁),
    intervalIntegral.integral_sub intervalIntegrable_const (intsq.div_const 2),intervalIntegral.integral_const,
    smul_eq_mul,intervalIntegral.integral_div] at I
  have endpoint : x t₀=y := by simp [x]
  change H t₁-finiteProtectedHLSlowHeight φ hφ p s x₀ r L t₀ y=_
  rw [←endpoint]
  exact I.symm
end KS.Stability