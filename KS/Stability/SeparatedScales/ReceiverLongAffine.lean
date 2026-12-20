import KS.Stability.Reverse.JointActualFlatSlope
import KS.Stability.SeparatedScales.ReceiverLogCore
open Set Filter MeasureTheory
namespace KS.Stability

/-- On the full long normalized plateau subtract its left endpoint. This
uses only a true endpoint oscillation, never an a priori affine slope. -/
theorem separated_scale_receiver_long_affine {M g b d q s C : ℝ} (hm : 1≤M) (cp : 0≤C)
    (s1 : g-b≤ -(d+q)) (s2 : b-30*s≤ -2*(d+q)) :
    let L:=M^b
    let P:=M^(-(d+q))
    ∀ f : ℝ→ℝ,ContDiff ℝ 2 f → |f L-f (-L)|≤C*M^g →
    (∫ y in (-L)..L,(deriv (deriv f) y)^2)≤M^(-30*s) →
    ∀ y∈Icc (-L) L,|deriv f y|≤(3*C+2)*P := by
  intro L P f cf osc cost y yy
  have vp:=zero_lt_one.trans_le hm
  have lp : 0<L:=Real.rpow_pos_of_pos vp _
  have Pp : 0<P:=Real.rpow_pos_of_pos vp _
  let F:=fun z=>f z-f (-L)
  have cF : ContDiff ℝ 2 F:=cf.sub contDiff_const
  have df : deriv F=deriv f:=by funext z;exact ((cf.differentiable (by decide) z).hasDerivAt.sub_const (f (-L))).deriv
  have zl : |F (-L)|≤C*M^g:=by dsimp only [F];rw [sub_self,abs_zero];exact mul_nonneg cp (Real.rpow_nonneg vp.le _)
  have sh:=reverse_joint_actual_flat_slope F cF (by linarith only [lp] : -L<L) zl osc y yy
  rw [df,show L- -L=2*L by ring] at sh
  have small := Real.rpow_le_rpow_of_exponent_le hm s1
  have pre : C*M^g/(2*L)≤C*P:=by
    apply (div_le_iff₀ (by positivity)).mpr
    have H:=mul_le_mul_of_nonneg_right small lp.le
    change M^(g-b)*M^b≤P*L at H
    rw [←Real.rpow_add vp,sub_add_cancel] at H
    nlinarith only [mul_le_mul_of_nonneg_left H cp,mul_nonneg (mul_nonneg cp Pp.le) lp.le]
  have pre0 : 0≤C*M^g/(2*L):=by positivity
  have cmp : L*M^(-30*s)≤P^2:=by
    dsimp only [L,P];rw [←Real.rpow_add vp,←Real.rpow_natCast _ 2,←Real.rpow_mul vp.le]
    apply Real.rpow_le_rpow_of_exponent_le hm
    norm_num;linarith only [s2]
  have one:=pow_le_pow_left₀ pre0 pre 2
  have two:=mul_le_mul_of_nonneg_left cost lp.le
  apply (sq_le_sq.mp ?_).trans_eq (abs_of_nonneg (by positivity))
  nlinarith only [sh,one,two,cmp,sq_nonneg (C*P),sq_nonneg P,mul_nonneg (mul_nonneg cp Pp.le) Pp.le]

/-- At physical wing locations the extra normalized distance kR≤M^d
exactly cancels the allocated factor. -/
theorem separated_scale_receiver_long_affine_values {M g b d q s C A : ℝ}
    (hm : 1≤M) (cp : 0≤C) (s1 : g-b≤ -(d+q)) (s2 : b-30*s≤ -2*(d+q))
    (span : 2*M^d≤M^b) (f : ℝ→ℝ) (cf : ContDiff ℝ 2 f)
    (osc : |f (M^b)-f (-(M^b))|≤C*M^g)
    (cost : (∫ y in (-(M^b))..M^b,(deriv (deriv f) y)^2)≤M^(-30*s))
    (anchor : |f 0|≤A*M^(-q)) :
    ∀ y,|y|≤2*M^d → |f y|≤(A+2*(3*C+2))*M^(-q) := by
  have vp:=zero_lt_one.trans_le hm
  let L:=M^b
  have lp : 0≤L:=Real.rpow_nonneg vp.le _
  have slopes:=separated_scale_receiver_long_affine hm cp s1 s2 f cf osc cost
  intro y hy
  have yy : y∈Icc (-L) L:=abs_le.mp (hy.trans span)
  have zero : (0:ℝ)∈Icc (-L) L:=⟨neg_nonpos.mpr lp,lp⟩
  have h:=Convex.norm_image_sub_le_of_norm_deriv_le (f:=f) (fun z _=>cf.differentiable (by decide) z)
    (fun z (hz : z∈Icc (-L) L)=>by simpa only [Real.norm_eq_abs] using slopes z hz) (convex_Icc _ _) zero yy
  simp only [Real.norm_eq_abs,sub_zero] at h
  have r:=mul_le_mul_of_nonneg_left hy (show 0≤(3*C+2)*M^(-(d+q)) by positivity)
  have join : M^(-(d+q))*M^d=M^(-q):=by rw [←Real.rpow_add vp];congr 1;ring
  have g : (3*C+2)*M^(-(d+q))*(2*M^d)=2*(3*C+2)*M^(-q):=by rw [←join];ring
  rw [g] at r
  linarith only [abs_sub_abs_le_abs_sub (f y) (f 0),h,r,anchor]

end KS.Stability

