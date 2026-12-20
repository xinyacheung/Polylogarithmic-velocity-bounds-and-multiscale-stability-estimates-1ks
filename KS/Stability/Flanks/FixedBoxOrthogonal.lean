import KS.Stability.Reverse.JointFinitePhaseOrthogonality
import KS.Stability.Flanks.PhysicalCenterCaps
open Set Filter MeasureTheory SchwartzMap
open scoped ContDiff
namespace KS.Stability

/-- Fixed-box phase stationarity for a single frozen physical wave.
It follows directly from touching the box infimum, including its
normalizing factor 1/2, and uses the square of the actual cutoff. -/
theorem macro_flank_fixed_box_orthogonal {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {t l r k m ξ Z D : ℝ} (tp : 0<t) (lr : l≤r) (kp : 0<k) (zp : 0≤Z) (dp : 0≤D)
    (Φ ψ : ℝ→ℝ) (cf : ContDiff ℝ 1 Φ) (wc : Continuous ψ)
    (cap : ∀ y,|Φ y|≤Z ∧ |deriv Φ y|≤D)
    (off : ∀ x∉Ioc l r,ψ x=0) :
    let U:=physicalKSHeightSlope φ hφ t
    let S:=fun q x=>m+k^3*Φ (k*(x-q))
    let G:=fun q=>∫ x in l..r,(ψ x)^2*(U x-S q x)^2/2
    sInf (range G)=G ξ → (∫ x in l..r,(ψ x)^2*(U x-S ξ x)*deriv (S ξ) x)=0 := by
  intro U S G touch
  let F:=fun y=>m+k^3*Φ (k*y)
  let χ:=fun x=>(ψ x)^2
  have fC : ContDiff ℝ 1 F:=contDiff_const.add (contDiff_const.mul (cf.comp (contDiff_const.mul contDiff_id)))
  have dF (y : ℝ) : deriv F y=k^3*(deriv Φ (k*y)*k):=by
    have H:=((((cf.differentiable (by decide)) (k*y)).hasDerivAt.comp y ((hasDerivAt_id y).const_mul k)).const_mul (k^3)).const_add m
    change HasDerivAt F (k^3*(deriv Φ (k*y)*(k*1))) y at H
    simpa only [mul_one] using H.deriv
  have e0 (x : ℝ) (hx:x∉Ioc l r) : χ x=0:=by dsimp only [χ];rw [off x hx];norm_num
  have ck : HasCompactSupport χ:=HasCompactSupport.intro (K:=Icc l r) isCompact_Icc
    (fun x hx=>e0 x (fun H=>hx (Ioc_subset_Icc_self H)))
  have box (f : ℝ→ℝ) : (∫ x in l..r,χ x*f x)=∫ x,χ x*f x:=by
    rw [intervalIntegral.integral_of_le lr]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx=>by rw [e0 _ hx,zero_mul])
  have eq (q : ℝ) : (∫ x,χ x*(U x-F (x-q))^2)=2*G q:=by
    rw [←box]
    dsimp only [G]
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const]
    change (∫ x in l..r,χ x*(U x-F (x-q))^2)=2*((∫ x in l..r,χ x*(U x-F (x-q))^2)*2⁻¹)
    ring
  have lower : BddBelow (range G):=by
    refine ⟨0,?_⟩
    rintro _ ⟨q,rfl⟩
    exact intervalIntegral.integral_nonneg lr (fun x _=>by positivity)
  have fcap (y : ℝ) : |F y|≤|m|+k^3*Z+k^4*D ∧ |deriv F y|≤|m|+k^3*Z+k^4*D:=by
    have a1:=mul_le_mul_of_nonneg_left (cap (k*y)).1 (pow_nonneg kp.le 3)
    have a2:=mul_le_mul_of_nonneg_left (cap (k*y)).2 (pow_nonneg kp.le 4)
    have a3:=abs_add_le m (k^3*Φ (k*y))
    rw [abs_mul,abs_of_nonneg (pow_nonneg kp.le 3)] at a3
    dsimp only [F] at a3 ⊢
    constructor
    · linarith only [a1,a3,mul_nonneg (pow_nonneg kp.le 4) dp]
    · change |deriv F y|≤_
      rw [dF,abs_mul,abs_mul,abs_of_pos kp,abs_of_nonneg (pow_nonneg kp.le 3)]
      linarith only [a2,abs_nonneg m,mul_nonneg (pow_nonneg kp.le 3) zp]
  have orth:=reverse_joint_finite_phase_orthogonality U F χ (physicalKSHeightSlope_space_contDiff_four φ hφ tp).continuous fC (wc.pow 2) ck
    (show 0≤|m|+k^3*Z+k^4*D by positivity) fcap (s:=ξ) (Eventually.of_forall (fun q=>by
      change (∫ y,χ y*(U y-F (y-ξ))^2)≤∫ y,χ y*(U y-F (y-q))^2
      rw [eq,eq,←touch];exact mul_le_mul_of_nonneg_left (csInf_le lower ⟨q,rfl⟩) (by norm_num)))
  have chain (x : ℝ) : deriv (S ξ) x=deriv F (x-ξ):=by
    change deriv (fun y=>F (y-ξ)) x=_
    exact deriv_comp_sub_const F ξ x
  simp_rw [chain]
  change (∫ x in l..r,χ x*(U x-F (x-ξ))*deriv F (x-ξ))=0
  simp_rw [mul_assoc]
  rw [box]
  convert orth using 1
  apply integral_congr_ae
  exact Eventually.of_forall fun x=>by ring
end KS.Stability
