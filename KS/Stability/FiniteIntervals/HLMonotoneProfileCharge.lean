import KS.Stability.Reverse.JointLocalMixedFlux
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
private theorem residual_point {b e y p d : ℝ} (hb : |e|≤b^3) :
    -(e*y*p)≤(b^2/2)*(p^2+y*d)+d^2/8+b^4*y^2 := by
  have E : -(e*y*p)≤b^3*|y| *|p| := calc
    _ ≤ |e*y*p| := neg_le_abs _
    _ = |e| *|y| *|p| := by rw [abs_mul,abs_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (abs_nonneg _)) (abs_nonneg _)
  have cost:=sq_nonneg (b*|p|-b^2*|y|)
  ring_nf at cost
  simp only [sq_abs] at cost
  nlinarith only [E,cost,sq_nonneg (d+2*b^2*y)]
/-- Positive compression is controlled in an arbitrary clamped cell by
distance to *any* decreasing profile. Neither the negative gradient nor
the total amplitude of that background enters the rate. -/
theorem finite_HL_monotone_profile_charge (U S Y : ℝ→ℝ) {a z b σ : ℝ} (az : a≤z)
    (u : ContDiff ℝ 1 U) {K : NNReal} (s : LipschitzWith K S) (y : ContDiff ℝ 1 Y)
    (ac : AbsolutelyContinuousOnInterval (deriv Y) a z)
    (dd : ∀ᵐ x ∂volume,DifferentiableAt ℝ (deriv Y) x)
    (i₂ : IntervalIntegrable (fun x=>(deriv (deriv Y) x)^2) volume a z)
    (yl : Y a=0) (yr : Y z=0)
    (approx : ∀ x∈Icc a z, |U x-S x|≤b^3) (upper : ∀ x∈Icc a z,deriv S x≤σ) :
    (∫ x in a..z,deriv U x*(Y x)^2)/2≤(∫ x in a..z,(deriv (deriv Y) x)^2)/8+
      (b^4+σ/2)*(∫ x in a..z,(Y x)^2) := by
  let F:=fun x=>(U x-S x)*(Y x)^2
  let G:=fun x=>Y x*deriv Y x
  have fAC : AbsolutelyContinuousOnInterval F a z:=(u.contDiffOn.absolutelyContinuousOnInterval.sub s.lipschitzOnWith.absolutelyContinuousOnInterval).fun_mul (y.pow 2).contDiffOn.absolutelyContinuousOnInterval
  have gAC : AbsolutelyContinuousOnInterval G a z:=y.contDiffOn.absolutelyContinuousOnInterval.fun_mul ac
  have i₀ : IntervalIntegrable (fun x=>(Y x)^2) volume a z :=((y.continuous.pow 2).intervalIntegrable (μ:=volume) a z)
  have lu:=(u.continuous_deriv_one.mul (y.continuous.pow 2)).intervalIntegrable (μ:=volume) a z
  let rhs:=fun x=>(1/2:ℝ)*deriv F x+(b^2/2)*deriv G x+(1/8:ℝ)*(deriv (deriv Y) x)^2+(b^4+σ/2)*(Y x)^2
  have fI:=fAC.intervalIntegrable_deriv.const_mul (1/2:ℝ)
  have gI:=gAC.intervalIntegrable_deriv.const_mul (b^2/2)
  have dI:=i₂.const_mul (1/8:ℝ)
  have yI:=i₀.const_mul (b^4+σ/2)
  have est : (∫ x in a..z,(1/2:ℝ)*(deriv U x*(Y x)^2))≤∫ x in a..z,rhs x := by
    apply intervalIntegral.integral_mono_ae_restrict az (lu.const_mul _) (((fI.add gI).add dI).add yI)
    filter_upwards [ae_restrict_of_ae dd,ae_restrict_of_ae s.ae_differentiableAt_real,ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=a) (b:=z))] with x D SxD hx
    have dF:=((((u.differentiable (by decide)) x).hasDerivAt.sub SxD.hasDerivAt).mul (((y.differentiable (by decide)) x).hasDerivAt.pow 2)).deriv
    have dG:=((((y.differentiable (by decide)) x).hasDerivAt).mul D.hasDerivAt).deriv
    change deriv F x=(deriv U x-deriv S x)*(Y x)^2+(U x-S x)*_ at dF
    change deriv G x=deriv Y x*deriv Y x+Y x*deriv (deriv Y) x at dG
    change (1/2:ℝ)*(deriv U x*(Y x)^2)≤(1/2:ℝ)*deriv F x+(b^2/2)*deriv G x+(1/8:ℝ)*(deriv (deriv Y) x)^2+(b^4+σ/2)*(Y x)^2
    rw [dF,dG]
    have K:=residual_point (y:=Y x) (p:=deriv Y x) (d:=deriv (deriv Y) x) (approx x hx)
    have Sx:=mul_le_mul_of_nonneg_right (upper x hx) (sq_nonneg (Y x))
    norm_num
    nlinarith only [K,Sx]
  dsimp only [rhs] at est
  rw [intervalIntegral.integral_add ((fI.add gI).add dI) yI,intervalIntegral.integral_add (fI.add gI) dI,
    intervalIntegral.integral_add fI gI] at est
  simp only [intervalIntegral.integral_const_mul,fAC.integral_deriv_eq_sub,gAC.integral_deriv_eq_sub,
    F,G,yr,yl,zero_pow (by decide : 2≠0),mul_zero,zero_mul,sub_self,add_zero,zero_add] at est
  linarith only [est]
end KS.Stability