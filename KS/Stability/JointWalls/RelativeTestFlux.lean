import KS.Stability.JointWalls.RelativeEntropy
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The spatial divergence of the relative KS flux against a clamped
test requires only second derivatives of the velocity increment and of
the test mass, including for weak clamped curvatures. -/
theorem joint_wall_relative_test_flux (v Y : ℝ→ℝ) (a b : ℝ) (sv : ContDiff ℝ 4 v)
    (sy : ContDiff ℝ 1 Y) (ac : AbsolutelyContinuousOnInterval (deriv Y) a b)
    (ya : Y a=0) (yb : Y b=0) :
    let V:=fun i=>iteratedDeriv i v
    let F:=fun x=>v x*(V 1 x+V 3 x)-V 1 x*V 2 x
    let S:=fun x=>(v x)^2/2+v x*V 2 x-(V 1 x)^2
    let m:=fun x=>(Y x)^2
    (∫ x in a..b,m x*deriv F x)=∫ x in a..b,deriv (deriv m) x*S x := by
  intro V F S m
  have v1 : ContDiff ℝ 1 v:=sv.of_le (by norm_num)
  have c1 (i : ℕ) (hi : i≤3) : ContDiff ℝ 1 (V i):=(contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp (sv.of_le (by exact_mod_cast (show i+1≤4 by omega)))).2
  have fc : ContDiff ℝ 1 F:=(v1.mul ((c1 1 (by decide)).add (c1 3 (by decide)))).sub ((c1 1 (by decide)).mul (c1 2 (by decide)))
  have sc : ContDiff ℝ 1 S:=(((v1.pow 2).div_const 2).add (v1.mul (c1 2 (by decide)))).sub ((c1 1 (by decide)).pow 2)
  have vd (i : ℕ) (hi : i<4) (x : ℝ) : HasDerivAt (V i) (V (i+1) x) x:=by
    simpa only [V,iteratedDeriv_succ] using (sv.differentiable_iteratedDeriv i (by exact_mod_cast hi) x).hasDerivAt
  have sd (x : ℝ) : deriv S x=F x:=by
    have d : HasDerivAt v (V 1 x) x:=by simpa only [V,iteratedDeriv_zero] using vd 0 (by decide) x
    have H:=((((d.pow 2).div_const 2).add (d.mul (vd 2 (by decide) x))).sub ((vd 1 (by decide) x).pow 2)).deriv
    change deriv S x=_ at H
    rw [H]
    dsimp only [F];ring
  have md (x : ℝ) : deriv m x=2*Y x*deriv Y x:=by
    have H:=(((sy.differentiable (by decide) x).hasDerivAt).pow 2).deriv
    change deriv m x=_ at H
    rw [H];simp
  have ma : AbsolutelyContinuousOnInterval m a b:=(sy.pow 2).contDiffOn.absolutelyContinuousOnInterval
  have mda : AbsolutelyContinuousOnInterval (deriv m) a b:=by
    rw [show deriv m=(fun x=>2*Y x*deriv Y x) from funext md]
    exact ((contDiff_const.mul sy).contDiffOn.absolutelyContinuousOnInterval).fun_mul ac
  have I:=ma.integral_mul_deriv_eq_deriv_mul fc.contDiffOn.absolutelyContinuousOnInterval
  have II:=mda.integral_mul_deriv_eq_deriv_mul sc.contDiffOn.absolutelyContinuousOnInterval
  simp only [m,ya,yb,zero_pow (by decide : 2≠0),zero_mul,sub_zero,zero_sub] at I
  change (∫ x in a..b,m x*deriv F x)= -(∫ x in a..b,deriv m x*F x) at I
  simp_rw [sd] at II
  simp only [md b,md a,yb,ya,mul_zero,zero_mul,sub_zero,zero_sub] at II
  linarith only [I,II]
end KS.Stability