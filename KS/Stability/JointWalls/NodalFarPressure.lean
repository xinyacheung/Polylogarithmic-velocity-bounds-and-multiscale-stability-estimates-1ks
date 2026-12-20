import KS.Stability.JointWalls.NodalCorePressure
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Algebraic storage restoring a full bending term in clamped
interpolation; its interval integral vanishes at the two zero walls. -/
private theorem nodal_mixed_point (k u v z : ℝ) :
    k*|v*z|≤z^2/8+64*k^4*u^2+4*k^2*(v^2+u*z) := by
  have H:=sq_nonneg (|z|/4-2*k*|v|)
  ring_nf at H
  simp only [sq_abs] at H
  rw [abs_mul]
  nlinarith only [H,sq_nonneg (z/4+8*k^2*u)]

/-- The remaining term in the original pressure has literal support
where the absolute logarithmic slope of the test is below 1/ℓ.
No derivative of this nonsmooth residual weight is taken. -/
theorem joint_wall_nodal_far_pressure (U Y : ℝ→ℝ) {a b ℓ p V : ℝ}
    (ord : a≤b) (lp : 0<ℓ) (vp : 0≤V) (cu : ContDiff ℝ 1 U) (cy : ContDiff ℝ 1 Y)
    (ac : AbsolutelyContinuousOnInterval (deriv Y) a b)
    (i₂ : IntervalIntegrable (fun x=>(deriv (deriv Y) x)^2) volume a b)
    (ya : Y a=0) (yb : Y b=0) (cap : ∀ x∈Icc a b,|U x-p|≤V) :
    let v:=deriv Y
    let Q:=fun x=>max ((Y x)^2-(ℓ*v x)^2) 0
    (∀ x,Q x≠0 → ℓ*|v x| < |Y x|) ∧
    (∫ x in a..b,deriv U x*(Y x)^2)/2≤(∫ x in a..b,deriv U x*Q x)/2+
      (∫ x in a..b,(deriv v x)^2)/8+1024*V^4*ℓ^8*(∫ x in a..b,(Y x)^2) := by
  intro v Q
  constructor
  · intro x hx
    by_contra! h
    have H:=pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs,mul_pow,sq_abs,←mul_pow] at H
    exact hx (max_eq_right (sub_nonpos.mpr H))
  let F:=fun x=>min ((Y x)^2) ((ℓ*v x)^2)
  have f : Continuous F:=(cy.continuous.pow 2).min ((continuous_const.mul cy.continuous_deriv_one).pow 2)
  have q : Continuous Q:=((cy.continuous.pow 2).sub ((continuous_const.mul cy.continuous_deriv_one).pow 2)).max continuous_const
  have row (x : ℝ) : deriv U x*(Y x)^2=deriv U x*Q x+deriv U x*F x:=by
    rcases le_total ((Y x)^2) ((ℓ*v x)^2) with h|h
    · simp [Q,F,max_eq_right (sub_nonpos.mpr h),min_eq_left h]
    · rw [show Q x=(Y x)^2-(ℓ*v x)^2 from max_eq_left (sub_nonneg.mpr h),show F x=(ℓ*v x)^2 from min_eq_right h]
      ring
  let k:=2*V*ℓ^2
  have near:=joint_wall_nodal_core_pressure U Y ord lp vp cu cy ac ya yb cap
  change |(∫ x in a..b,deriv U x*F x)/2|≤k*(∫ x in a..b,|v x*deriv v x|) at near
  let J:=fun x=>Y x*v x
  have acJ : AbsolutelyContinuousOnInterval J a b:=cy.contDiffOn.absolutelyContinuousOnInterval.fun_mul ac
  have mix : IntervalIntegrable (fun x=>|v x*deriv v x|) volume a b:=
    (ac.intervalIntegrable_deriv.continuousOn_mul ac.continuousOn).abs
  have s₀:=((cy.continuous.pow 2).intervalIntegrable (μ:=volume) a b).const_mul (64*k^4)
  have est:=intervalIntegral.integral_mono_ae_restrict ord (mix.const_mul k)
    (((i₂.const_mul (1/8:ℝ)).add s₀).add (acJ.intervalIntegrable_deriv.const_mul (4*k^2))) (by
      apply (ae_restrict_iff' measurableSet_Icc).2
      filter_upwards [ac.ae_differentiableAt] with x dx hx
      have ux : x∈uIcc a b:=by rwa [uIcc_of_le ord]
      have j:=((cy.differentiable (by decide) x).hasDerivAt.mul (dx ux).hasDerivAt).deriv
      change deriv J x=v x*v x+Y x*deriv v x at j
      change k*|v x*deriv v x|≤(1/8:ℝ)*(deriv v x)^2+64*k^4*(Y x)^2+4*k^2*deriv J x
      rw [j,←pow_two]
      linarith only [nodal_mixed_point k (Y x) (v x) (deriv v x)])
  change (∫ x in a..b,k*|v x*deriv v x|)≤
    ∫ x in a..b,((1/8:ℝ)*(deriv v x)^2+64*k^4*(Y x)^2)+4*k^2*deriv J x at est
  rw [intervalIntegral.integral_add (f:=fun x=>(1/8:ℝ)*(deriv v x)^2+64*k^4*(Y x)^2) (g:=fun x=>4*k^2*deriv J x) ((i₂.const_mul _).add s₀) (acJ.intervalIntegrable_deriv.const_mul _),
    intervalIntegral.integral_add (f:=fun x=>(1/8:ℝ)*(deriv v x)^2) (g:=fun x=>64*k^4*(Y x)^2) (i₂.const_mul _) s₀] at est
  simp only [intervalIntegral.integral_const_mul,acJ.integral_deriv_eq_sub,J,ya,yb,zero_mul,sub_self,mul_zero,add_zero] at est
  rw [show 64*k^4=1024*V^4*ℓ^8 by dsimp only [k];ring] at est
  simp_rw [row]
  rw [intervalIntegral.integral_add (f:=fun x=>deriv U x*Q x) (g:=fun x=>deriv U x*F x) ((cu.continuous_deriv_one.mul q).intervalIntegrable ..) ((cu.continuous_deriv_one.mul f).intervalIntegrable ..)]
  linarith only [est,(le_abs_self _).trans near]
end KS.Stability