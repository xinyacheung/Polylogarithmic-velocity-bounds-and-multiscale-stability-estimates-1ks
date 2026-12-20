import KS.Stability.JointWalls.NodalFarPressure
open Set MeasureTheory
namespace KS.Stability

/-- Absorption in the actual finite interval. A zero value or a zero
first derivative at either endpoint suffices, including either parity
at the middle of a split physical cutoff. -/
theorem reverse_joint_viscous_derivative_payment
    (Φ g : ℝ→ℝ) {a b ε ν : ℝ} (ab : a≤b) (ep : 0≤ε) (np : 0<ν)
    (cf : Continuous Φ) (cg : ContDiff ℝ 1 g)
    (ac : AbsolutelyContinuousOnInterval (deriv g) a b)
    (i₂ : IntervalIntegrable (fun x=>(deriv (deriv g) x)^2) volume a b)
    (ga : g a*deriv g a=0) (gb : g b*deriv g b=0) :
    ε*(∫ x in a..b,(1-3*(Φ x)^4/20)*(deriv g x)^2) ≤
      ν/2*(∫ x in a..b,(deriv (deriv g) x)^2)+ε^2/(2*ν)*(∫ x in a..b,(g x)^2) := by
  let J := fun x=>g x*deriv g x
  have acJ : AbsolutelyContinuousOnInterval J a b :=
    cg.contDiffOn.absolutelyContinuousOnInterval.fun_mul ac
  have i₀:=((cg.continuous.pow 2).intervalIntegrable (μ:=volume) a b).const_mul (ε^2/(2*ν))
  have iw : Continuous (fun x=>(1-3*(Φ x)^4/20)*(deriv g x)^2) := by
    fun_prop (disch := assumption)
  have est:=intervalIntegral.integral_mono_ae_restrict ab ((iw.intervalIntegrable a b).const_mul ε)
    (((i₂.const_mul (ν/2)).add i₀).add (acJ.intervalIntegrable_deriv.const_mul ε)) (by
      apply (ae_restrict_iff' measurableSet_Icc).2
      filter_upwards [ac.ae_differentiableAt] with x dx hx
      have ux : x∈uIcc a b:=by rwa [uIcc_of_le ab]
      have dj:=((cg.differentiable (by decide) x).hasDerivAt.mul (dx ux).hasDerivAt).deriv
      change deriv J x=deriv g x*deriv g x+g x*deriv (deriv g) x at dj
      change ε*((1-3*(Φ x)^4/20)*(deriv g x)^2)≤
        (ν/2*(deriv (deriv g) x)^2+ε^2/(2*ν)*(g x)^2)+ε*deriv J x
      rw [dj]
      have young : -(ε*g x*deriv (deriv g) x) ≤
          ν/2*(deriv (deriv g) x)^2+ε^2/(2*ν)*(g x)^2 := by
        field_simp [np.ne']
        nlinarith only [sq_nonneg (ν*deriv (deriv g) x+ε*g x)]
      have pos := mul_nonneg (mul_nonneg ep (show 0≤(Φ x)^4 by positivity)) (sq_nonneg (deriv g x))
      linarith only [young,pos])
  change (∫ x in a..b,ε*((1-3*(Φ x)^4/20)*(deriv g x)^2))≤∫ x in a..b,
    (ν/2*(deriv (deriv g) x)^2+ε^2/(2*ν)*(g x)^2)+ε*deriv J x at est
  rw [intervalIntegral.integral_add (f:=fun x=>ν/2*(deriv (deriv g) x)^2+ε^2/(2*ν)*(g x)^2)
    (g:=fun x=>ε*deriv J x) ((i₂.const_mul _).add i₀) (acJ.intervalIntegrable_deriv.const_mul _),
    intervalIntegral.integral_add (f:=fun x=>ν/2*(deriv (deriv g) x)^2) (g:=fun x=>ε^2/(2*ν)*(g x)^2)
      (i₂.const_mul _) i₀] at est
  simpa only [intervalIntegral.integral_const_mul,acJ.integral_deriv_eq_sub,J,ga,gb,
    sub_self,mul_zero,add_zero] using est

end KS.Stability
