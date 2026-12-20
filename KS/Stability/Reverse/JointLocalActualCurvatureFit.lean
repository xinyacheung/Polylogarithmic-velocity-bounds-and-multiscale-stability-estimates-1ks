import KS.Stability.Reverse.JointLocalSixthShapeCap
import KS.Stability.Reverse.JointActualNormalizedCurvature
import KS.Stability.Reverse.JointShapeCurvaturePowers
open Set MeasureTheory
namespace KS.Stability

/-- On a physically protected descendant, the true local sixth derivative
and the actual physical curvature expenditure imply all three higher jets
on the same fitted layer with scale k and phase ξ. -/
theorem reverse_joint_local_actual_curvature_fit :
    ∃ B ≥ 1, ∀ {φ : H1} {hφ} {p s a b u v r t k ξ m θ J Z C L : ℝ},
    0<r → r^2≤1 → 0<a-4*r^4 →
    (∀ τ∈Icc (a-4*r^4) b,∀ z∈Icc (u-8*r) (v+8*r),
      |physicalKSGalileanVelocity φ hφ p s τ z|≤(r^3)⁻¹) →
    t∈Icc a b → 0<k → 0<θ → θ≤1 → 0≤J → 0≤Z → θ≤J*k^3*r^3 →
    0≤L → B*J^3+Z≤C →
    ∀ (Φ ψ : ℝ→ℝ),ContDiff ℝ 6 Φ → (∀ y, |iteratedDeriv 6 Φ y|≤Z) →
    let U := physicalKSHeightSlope φ hφ t
    let V := fun x => U x-m-k^3*Φ (k*(x-ξ))
    let f := fun y => (U (ξ+k⁻¹*y)-m)/k^3-Φ y
    (∀ x∈Ioo (ξ-L/k) (ξ+L/k), ψ x=1) →
    (∀ y∈Icc (-L) L, ξ+k⁻¹*y-p*(t-s)∈Icc u v) →
    (∫ x in (ξ-L/k)..(ξ+L/k),(deriv (deriv (ψ*V)) x)^2)≤k^9*(C^2*θ^30) →
    ∀ y, -L≤y → y+16*θ^4≤L →
      |iteratedDeriv 2 f y|≤99361*C*θ^13 ∧
      |iteratedDeriv 3 f y|≤6210*C*θ^9 ∧ |iteratedDeriv 4 f y|≤388*C*θ^5 := by
  obtain ⟨B,hB,H⟩ := reverse_joint_local_sixth_shape_cap
  refine ⟨B,hB,?_⟩
  intro φ hφ p s a b u v r t k ξ m θ J Z C L rp r1 age amp ht kp tp t1 jp zp win lp Cb Φ ψ cf cap U V f cut foot cost y yl yu
  have Bp : 0≤B := zero_le_one.trans hB
  have Cp : 0≤C := (add_nonneg (mul_nonneg Bp (pow_nonneg jp 3)) zp).trans Cb
  obtain ⟨smooth,hi⟩ := H (p:=p) (s:=s) (a:=a) (b:=b) (u:=u) (v:=v) (t:=t) (k:=k) (ξ:=ξ) (m:=m)
    rp r1 age amp ht kp tp t1 jp zp win Φ cf cap
  have E := reverse_joint_actual_normalized_curvature (φ:=φ) (hφ:=hφ) t k ξ m L kp lp Φ ψ cut
  have ec : (∫ x in (-L)..L,(iteratedDeriv 2 f x)^2)≤C^2*θ^30 := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using
      (le_of_mul_le_mul_left ((le_of_eq E).trans cost) (pow_pos kp 9))
  have small : y≤y+16*θ^4 := le_add_of_nonneg_right (by positivity)
  have int : IntervalIntegrable (fun x => (iteratedDeriv 2 f x)^2) volume (-L) L :=
    ((smooth.continuous_iteratedDeriv 2 (by norm_num)).pow 2).intervalIntegrable _ _
  have sub := intervalIntegral.integral_mono_interval (μ:=volume) (f:=fun x => (iteratedDeriv 2 f x)^2)
    yl small yu (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) int
  have hh (z : ℝ) (hz : z∈Icc y (y+16*θ^4)) : |iteratedDeriv 6 f z|≤C/θ^3 :=
    (hi z (foot z ⟨yl.trans hz.1,hz.2.trans yu⟩)).trans
      (div_le_div_of_nonneg_right Cb (pow_nonneg tp.le _))
  exact reverse_joint_shape_curvature_powers f smooth tp Cp (sub.trans ec) hh y ⟨le_rfl,small⟩
end KS.Stability
