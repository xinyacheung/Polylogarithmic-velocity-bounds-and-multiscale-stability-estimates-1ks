import KS.Stability.FiniteIntervals.HLJointSlowJet
import KS.Stability.PhysicalSpace.ActualGalileanRectangleJets
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Uniform integrand-level supply for the true lower comparison on any
fixed old physical birth interval, including its Galilean time shift. -/
theorem finite_HL_protected_lower_data :
    ∃ R : ℝ, 4≤R ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch a b u v x r L : ℝ),
      0<r → r^2≤1 → 0<L → 0<a-4*r^4 →
      (∀ t∈Icc (a-4*r^4) b,∀ y∈Icc (u-8*r) (v+8*r),
        |physicalKSGalileanVelocity φ hφ p epoch t y|≤(r^3)⁻¹) →
      let U := finiteProtectedHLSlowVelocity φ hφ p a (p*(a-epoch)+x) r L
      ∀ t z, a+r^4*(L*t)∈Icc a b → x+r*(L*z)∈Icc u v →
        |U t z|≤1 ∧ |-(L^3)⁻¹*iteratedDeriv 3 (U t) z-(r^2/L)*deriv (U t) z|≤R ∧
        |deriv (U t) z/L|≤R ∧ |iteratedDeriv 2 (U t) z/L^2|≤R ∧ |iteratedDeriv 3 (U t) z/L^3|≤R := by
  obtain ⟨J,hJ,rule⟩ := physicalKS_galilean_rectangle_jets_of_protected_amplitude
  let R := 4+2*J
  have JR : J≤R := by dsimp only [R]; linarith
  refine ⟨R,by dsimp only [R]; linarith,?_⟩
  intro φ hφ p epoch a b u v x r L hr hr₁ lp past old U t z ht hz
  let T := a+r^4*(L*t)
  let Y := x+r*(L*z)
  let x₀ := p*(a-epoch)+x
  have pos : 0<T := (past.trans_le (sub_le_self a (by positivity))).trans_le ht.1
  have phys : x₀+r*(L*z)+p*(T-a)=Y+p*(T-epoch) := by dsimp only [Y,x₀]; ring
  have cap := old T ⟨(sub_le_self a (by positivity)).trans ht.1,ht.2⟩ Y
    ⟨by linarith only [hz.1,hr],by linarith only [hz.2,hr]⟩
  have value : U t z=r^3*physicalKSGalileanVelocity φ hφ p epoch T Y := by
    change r^3*(physicalKSHeightSlope φ hφ T (x₀+r*(L*z)+p*(T-a))-p)=_
    rw [phys]; rfl
  have jb (n : ℕ) (n₁ : 0<n) (n₄ : n≤4) : |iteratedDeriv n (U t) z/L^n|≤J := by
    let V := physicalKSNormalizedVelocity φ hφ p a x₀ r (L*t)
    have hc : ContDiff ℝ 4 V := physicalKSNormalizedVelocity_space_smooth φ hφ pos
    have H := congrFun (iteratedDeriv_comp_const_mul (hc.of_le (show (n : ℕ∞ω)≤4 by exact_mod_cast n₄)) L) z
    change iteratedDeriv n (U t) z=L^n*iteratedDeriv n V (L*z) at H
    have G := physicalKS_normalized_positive_jet_scaling φ hφ (p:=p) (x₀:=x₀) pos n n₁ n₄ (L*z)
    change iteratedDeriv n V (L*z)=r^(n+3)*iteratedDeriv n (physicalKSHeightSlope φ hφ T) (x₀+r*(L*z)+p*(T-a)) at G
    rw [H,mul_div_cancel_left₀ _ (pow_ne_zero _ lp.ne'),G,phys,abs_mul,abs_of_pos (pow_pos hr _)]
    have J₀ := rule φ hφ p epoch hr hr₁ past old T ht Y hz n ⟨n₁,n₄⟩
    exact (mul_le_mul_of_nonneg_left J₀ (pow_nonneg hr.le _)).trans_eq (by field_simp [hr.ne'])
  have j₁ := jb 1 (by decide) (by decide)
  rw [iteratedDeriv_one,pow_one] at j₁
  have j₂ := jb 2 (by decide) (by decide)
  have j₃ := jb 3 (by decide) (by decide)
  refine ⟨?_,?_,j₁.trans JR,j₂.trans JR,j₃.trans JR⟩
  · rw [value,abs_mul,abs_of_pos (pow_pos hr _)]
    exact (mul_le_mul_of_nonneg_left cap (pow_nonneg hr.le _)).trans_eq (mul_inv_cancel₀ (pow_ne_zero _ hr.ne'))
  · have eq : -(L^3)⁻¹*iteratedDeriv 3 (U t) z-(r^2/L)*deriv (U t) z=
        -(iteratedDeriv 3 (U t) z/L^3)-r^2*(deriv (U t) z/L) := by ring
    rw [eq]; apply (abs_sub _ _).trans
    rw [abs_neg,abs_mul,abs_of_nonneg (sq_nonneg r)]
    have cost := mul_le_mul hr₁ j₁ (abs_nonneg _) zero_le_one
    dsimp only [R]; linarith
end KS.Stability
