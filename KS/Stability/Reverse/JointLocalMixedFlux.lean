import KS.Stability.Reverse.JointMixedSlopeSpending
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Cut-column flux on the comparison cell. Only the two value traces
at this cell are used. The Lipschitz ancestor field may be any actual collar extension. -/
theorem reverse_joint_local_mixed_flux (A Y : ℝ → ℝ) {l u ε : ℝ} (lu : l≤u) (hε : 0<ε)
    {K : NNReal} (kl : LipschitzWith K A) (cy : ContDiff ℝ 1 Y)
    (ac : AbsolutelyContinuousOnInterval (deriv Y) l u)
    (dy : ∀ᵐ x ∂volume,DifferentiableAt ℝ (deriv Y) x)
    (iq : IntervalIntegrable (fun x => (deriv (deriv Y) x)^2) volume l u) (yl : Y l=0) (yu : Y u=0) :
    (∫ x in l..u,(A x*deriv Y x)^2)≤ε*(∫ x in l..u,(deriv (deriv Y) x)^2)+
      ε⁻¹*(∫ x in l..u,(A x^2*Y x)^2)+4*(∫ x in l..u,(deriv A x*Y x)^2) := by
  let Z := fun x => A x^2*Y x
  let H := fun x => deriv A x*Y x
  let T := fun x => A x*deriv Y x
  let D := deriv (deriv Y)
  let f := fun x => Z x*deriv Y x
  have ka := kl.lipschitzOnWith.absolutelyContinuousOnInterval (a:=l) (b:=u)
  have fAC : AbsolutelyContinuousOnInterval f l u := by
    simpa only [f,Z,sq] using (((ka.fun_mul ka).fun_mul cy.contDiffOn.absolutelyContinuousOnInterval).fun_mul ac)
  have iz := (((kl.continuous.pow 2).mul cy.continuous).pow 2).intervalIntegrable (μ:=volume) l u
  have it := ((kl.continuous.mul cy.continuous_deriv_one).pow 2).intervalIntegrable (μ:=volume) l u
  have ih : IntervalIntegrable (fun x => (H x)^2) volume l u := by
    have I := ((cy.continuous.pow 2).intervalIntegrable (μ:=volume) l u).const_mul ((K:ℝ)^2)
    apply I.mono_fun' ((((measurable_deriv A).mul cy.continuous.measurable).pow_const 2).aestronglyMeasurable)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    change (deriv A x*Y x)^2≤(K:ℝ)^2*(Y x)^2
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h := norm_deriv_le_of_lipschitz (x₀:=x) kl
    rw [Real.norm_eq_abs] at h
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have eqd : ∀ᵐ x ∂volume,deriv f x=(T x)^2+Z x*D x+2*(H x*T x) := by
    filter_upwards [kl.ae_differentiableAt_real,dy] with x hx hd
    have e := ((((hx.hasDerivAt.pow 2).mul ((cy.differentiable (by decide)) x).hasDerivAt).mul hd.hasDerivAt)).deriv
    change deriv (A^2*Y*deriv Y) x=_
    rw [e]
    dsimp only [Pi.mul_apply,Pi.pow_apply,T,Z,D,H]
    ring
  have rhs := (((fAC.intervalIntegrable_deriv.const_mul 2).add (iq.const_mul ε)).add (iz.const_mul ε⁻¹)).add (ih.const_mul 4)
  have point : ∀ᵐ x ∂volume,(T x)^2≤2*deriv f x+ε*(D x)^2+ε⁻¹*(Z x)^2+4*(H x)^2 := by
    filter_upwards [eqd] with x ex
    rw [ex]
    have z : 0≤ε*(D x)^2+ε⁻¹*(Z x)^2+2*(Z x*D x) := by
      apply nonneg_of_mul_nonneg_right _ hε
      field_simp [hε.ne']
      nlinarith only [sq_nonneg (ε*D x+Z x)]
    nlinarith only [z,sq_nonneg (T x+2*H x)]
  have M := intervalIntegral.integral_mono_ae lu it rhs point
  rw [intervalIntegral.integral_add _ (ih.const_mul 4), intervalIntegral.integral_add _ (iz.const_mul ε⁻¹),
    intervalIntegral.integral_add (fAC.intervalIntegrable_deriv.const_mul 2) (iq.const_mul ε)] at M
  · simp only [intervalIntegral.integral_const_mul,fAC.integral_deriv_eq_sub,f,Z,yl,yu,mul_zero,zero_mul,sub_self,zero_add] at M
    exact M
  · exact (fAC.intervalIntegrable_deriv.const_mul 2).add (iq.const_mul ε)
  · exact ((fAC.intervalIntegrable_deriv.const_mul 2).add (iq.const_mul ε)).add (iz.const_mul ε⁻¹)
end KS.Stability
