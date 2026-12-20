import KS.Stability.Reverse.JointFinitePhaseOrthogonality
import KS.Stability.Reverse.JointGalileanCoreAbsorption
open Set Filter MeasureTheory
open scoped Topology
namespace KS.Stability

/-- Differentiate the original physical relative energy at its finite phase
minimizer, then put the resulting equation in the normalized coordinates of
the same physical solution. The actual midpoint and amplitude are fixed in the
phase variation. -/
theorem reverse_joint_actual_normalized_phase {φ : H1} {hφ}
    {t k ξ m : ℝ} (ht : 0<t) (kp : 0<k) (Φ χ : ℝ → ℝ)
    (cf : ContDiff ℝ 1 Φ) (cw : Continuous χ)
    (compact : HasCompactSupport χ) {B : ℝ} (bp : 0≤B)
    (cap : ∀ x,|Φ x|≤B ∧ |deriv Φ x|≤B) :
    let U := physicalKSHeightSlope φ hφ t
    let P := fun Y => ∫ x,χ x*(U x-m-k^3*Φ (k*(x-Y)))^2
    let loc := fun y => ξ+k⁻¹*y
    let u := fun y => (U (loc y)-m)/k^3
    let ω := fun y => χ (loc y)
    (∀ Y,P ξ≤P Y) →
    ∫ y,(u y-Φ y)*(ω y*deriv Φ y)=0 := by
  intro U P loc u ω min
  have Uc := (physicalKSHeightSlope_space_contDiff_four φ hφ ht).continuous
  have lc : Continuous loc := continuous_const.add (continuous_const.mul continuous_id)
  have uc : Continuous u := (((show Continuous U from Uc).comp lc).sub continuous_const).div_const _
  have wc : Continuous ω := cw.comp lc
  have wK : HasCompactSupport ω :=
    (compact.comp_homeomorph (Homeomorph.addLeft ξ)).comp_homeomorph
      (Homeomorph.mulLeft₀ k⁻¹ (inv_ne_zero kp.ne'))
  let Q := fun q => ∫ y,ω y*(u y-Φ (y-q))^2
  have changeVar (f : ℝ → ℝ) : (∫ y,f (loc y))=k*(∫ x,f x) := by
    change (∫ y,(fun x => f (ξ+x)) (k⁻¹*y))=_
    rw [Measure.integral_comp_inv_mul_left (fun x => f (ξ+x)) k,abs_of_pos kp,integral_add_left_eq_self,smul_eq_mul]
  have pay (q : ℝ) : Q q=k^(-5:ℤ)*P (loc q) := by
    let V := fun x => χ x*(U x-m-k^3*Φ (k*(x-loc q)))^2
    have H : (fun y => ω y*(u y-Φ (y-q))^2)=fun y => (k^3)⁻¹^2*V (loc y) := by
      funext y
      dsimp only [V,u,ω,loc]
      rw [show k*(ξ+k⁻¹*y-(ξ+k⁻¹*q))=y-q by field_simp; ring]
      field_simp
    change (∫ y,ω y*(u y-Φ (y-q))^2)=_
    rw [H,integral_const_mul,changeVar]
    change _=k^(-5:ℤ)*(∫ x,V x)
    norm_num [zpow_neg]
    field_simp
  have ph : IsLocalMin Q 0 := by
    apply Eventually.of_forall
    intro q
    rw [pay,pay]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa [loc] using min (loc q)
  simpa only [sub_zero] using reverse_joint_finite_phase_orthogonality u Φ ω uc cf wc wK bp cap ph
end KS.Stability

