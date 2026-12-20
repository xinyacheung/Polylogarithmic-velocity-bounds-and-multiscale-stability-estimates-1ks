import KS.Stability.FiniteIntervals.HLReentrySmallMassPoint
import KS.Stability.FiniteIntervals.HLReentryBackMass
import KS.Stability.FiniteIntervals.HLProtectedLowerData
open Set MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Genuine parent jets give a pointwise terminal improvement from the last
unit ball at scale r/k, also for k<1. The conclusion is in old physical units. -/
theorem finite_HL_reentry_actual_point :
    ∃ J : ℝ,1≤J ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (p q epoch a b u v x₀ s r k B : ℝ),0<r → r^2≤1 → 0<a-4*r^4 →
      s∈Icc a b → u≤x₀-r → x₀+r≤v → 0<k → 1≤B/k → |q|≤(r^3)⁻¹ →
      (∀ t∈Icc (a-4*r^4) b,∀ z∈Icc (u-8*r) (v+8*r),
        |physicalKSGalileanVelocity φ hφ p epoch t z|≤(r^3)⁻¹) →
      let X := x₀+p*(s-epoch)
      let U := physicalKSNormalizedVelocity φ hφ (p+q) s X (r/k) 0
      (∫ y in -B..B,(U y)^2)≤1 →
        |r^3*(physicalKSGalileanVelocity φ hφ p epoch s x₀-q)|^3≤4*J*k^5 := by
  obtain ⟨J,hJ,rule⟩ := physicalKS_galilean_rectangle_jets_of_protected_amplitude
  refine ⟨J,hJ,?_⟩
  intro φ hφ p q epoch a b u v x₀ s r k B rp h1 past ht left right kp big hq cap X U mass
  let V := physicalKSNormalizedVelocity φ hφ (p+q) s X r 0
  have sm : 0<s := (past.trans_le (sub_le_self a (by positivity))).trans_le ht.1
  have smooth : ContDiff ℝ 4 V := physicalKSNormalizedVelocity_space_smooth φ hφ (by simpa using sm)
  have scalar (y : ℝ) : V y=r^3*(physicalKSGalileanVelocity φ hφ p epoch s (x₀+r*y)-q) := by
    dsimp only [V,physicalKSNormalizedVelocity,physicalKSGalileanVelocity,X]; simp only [mul_zero,add_zero,sub_self]
    rw [show x₀+p*(s-epoch)+r*y=x₀+r*y+p*(s-epoch) by ring]; ring
  have origin : V 0=r^3*(physicalKSGalileanVelocity φ hφ p epoch s x₀-q) := by simpa using scalar 0
  rw [←origin]
  have atZero := cap s ⟨(sub_le_self a (by positivity)).trans ht.1,ht.2⟩ x₀ ⟨by linarith only [left,rp],by linarith only [right,rp]⟩
  have v0 : |V 0|≤2 := by
    rw [origin,abs_mul,abs_of_pos (pow_pos rp _)]
    calc
      _ ≤ r^3*((r^3)⁻¹+(r^3)⁻¹) := mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add atZero hq)) (pow_nonneg rp.le _)
      _ = 2 := by field_simp [rp.ne']; ring
  have deriv_bound (y : ℝ) (hy : y∈Icc (-1:ℝ) 1) : ‖deriv V y‖≤J := by
    have ylo := mul_le_mul_of_nonneg_left hy.1 rp.le
    have yhi := mul_le_mul_of_nonneg_left hy.2 rp.le
    have loc : x₀+r*y∈Icc u v := ⟨by linarith only [left,ylo],by linarith only [right,yhi]⟩
    have oldjet := rule φ hφ p epoch rp h1 past cap s ht (x₀+r*y) loc 1 (by decide)
    have g := physicalKS_normalized_positive_jet_scaling φ hφ (p:=p+q) (s:=s) (x₀:=X) (r:=r) (τ:=0) (by simpa using sm) 1 (by decide) (by decide) y
    simp only [mul_zero,add_zero,sub_self,iteratedDeriv_one] at g
    change deriv V y=r^4*deriv (physicalKSHeightSlope φ hφ s) (X+r*y) at g
    rw [Real.norm_eq_abs,g,abs_mul,abs_of_pos (pow_pos rp _),show X+r*y=x₀+r*y+p*(s-epoch) by dsimp [X]; ring]
    rw [iteratedDeriv_one] at oldjet
    exact (mul_le_mul_of_nonneg_left oldjet (pow_nonneg rp.le 4)).trans_eq (by field_simp [rp.ne'])
  apply finite_HL_reentry_small_mass_point big hJ v0
  · intro y hy
    simpa only [Real.norm_eq_abs,sub_zero] using Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x _ => smooth.differentiable (by norm_num) x) deriv_bound (convex_Icc ..) (by norm_num : (0:ℝ)∈Icc (-1:ℝ) 1) hy
  · exact (smooth.continuous.pow 2).intervalIntegrable ..
  · exact finite_HL_reentry_back_mass φ hφ (p+q) s X r k B kp mass
end KS.Stability
