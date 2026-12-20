import KS.Stability.SeparatedScales.ForwardPhaseShapeSchedule
import KS.Stability.Reverse.JointExpAbsMass
open Set MeasureTheory Filter
namespace KS.Stability.ForwardPhase
open RitzModeLedger

theorem pure_wave_cost {Φ:ℝ→ℝ} {Ct:ℝ} (F:FrozenReference Φ Ct) {k m ξ V c d:ℝ}
    (kp:0<k) (vp:0≤V) (ku:k^3≤V) (cd:c≤d) (χ R:ℝ→ℝ) (cc:Continuous χ) (cr:Continuous R)
    (cap:∀ x∈Icc c d,|χ x*R x|≤4*V):
    let S:=fun x=>m+k^3*Φ (k*(x-ξ))
    let defect:=fun x=> -iteratedDeriv 4 S x-iteratedDeriv 2 S x-(S x-m)*deriv S x
    (∀ x,deriv S x=k^4*deriv Φ (k*(x-ξ))) ∧
    (∀ x,defect x= -k^5*iteratedDeriv 2 Φ (k*(x-ξ))) ∧
    (∫ x in c..d,χ x*R x*defect x)≤2400*V*V^(4/3:ℝ):=by
  intro S defect
  have D (n:ℕ) (np:0<n) (nu:n≤6) (x:ℝ):iteratedDeriv n S x=k^(n+3)*iteratedDeriv n Φ (k*(x-ξ)):=by
    dsimp only [S];rw [iteratedDeriv_const_add np,iteratedDeriv_const_mul_field]
    let f:=fun v:ℝ=>Φ (k*v)
    change k^3*iteratedDeriv n (fun y=>f (y-ξ)) x=_
    rw [iteratedDeriv_comp_sub_const]
    change k^3*iteratedDeriv n (fun v=>Φ (k*v)) (x-ξ)=_
    rw [congrFun (iteratedDeriv_comp_const_mul (F.regular.of_le (by exact_mod_cast nu)) k) (x-ξ)]
    rw [pow_add];ring
  have D1 (x:ℝ):deriv S x=k^4*deriv Φ (k*(x-ξ)):=by simpa only [iteratedDeriv_one] using D 1 (by decide) (by decide) x
  have exactD (x:ℝ):defect x= -k^5*iteratedDeriv 2 Φ (k*(x-ξ)):=by
    dsimp only [defect];rw [D 4 (by decide) (by decide),D 2 (by decide) (by decide),D1]
    dsimp only [S];linear_combination -k^7*(F.wave (k*(x-ξ)))
  refine ⟨D1,exactD,?_⟩
  let e:=fun x:ℝ=>Real.exp (-(1/3:ℝ)*|x|)
  let E:=fun x:ℝ=>e (k*(x-ξ))
  obtain ⟨i0,p0⟩:=reverse_joint_exp_abs_mass (show (0:ℝ)<1/3 by norm_num)
  have I:Integrable E:=((integrable_comp_mul_left_iff e kp.ne').2 i0).comp_sub_right ξ
  have Ie:(∫ x,E x)=6/k:=by
    dsimp only [E];rw [integral_sub_right_eq_self (fun x:ℝ=>e (k*x)) ξ (μ:=volume),Measure.integral_comp_mul_left e,abs_of_pos (inv_pos.mpr kp),smul_eq_mul]
    change (k⁻¹*(∫ x,e x))=6/k
    rw [show (∫ x,e x)=2/(1/3:ℝ) from p0];ring
  have Er:(∫ x in c..d,E x)≤6/k:=by
    rw [intervalIntegral.integral_of_le cd,←Ie];exact setIntegral_le_integral I (.of_forall fun _=>(Real.exp_pos _).le)
  have J:Continuous (iteratedDeriv 2 Φ):=F.regular.continuous_iteratedDeriv _ (by norm_num)
  have eC:Continuous E:=by dsimp only [E,e];fun_prop
  have dC:Continuous defect:=by rw [funext exactD];apply continuous_const.mul;exact J.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have A:∀ x∈Icc c d,χ x*R x*defect x≤(400*V*k^5)*E x:=by
    intro x hx
    have H:=F.jets (k*(x-ξ)) 2 (by decide) (by decide)
    have h:|defect x|≤k^5*(100*E x):=by
      rw [exactD,abs_mul,abs_neg,abs_of_nonneg (pow_nonneg kp.le 5)]
      exact mul_le_mul_of_nonneg_left H (pow_nonneg kp.le _)
    apply (le_abs_self _).trans
    rw [abs_mul]
    apply (mul_le_mul (cap _ hx) h (abs_nonneg _) (by positivity)).trans_eq;ring
  have Q:=intervalIntegral.integral_mono_on (μ:=volume) cd (((cc.mul cr).mul dC).intervalIntegrable c d) ((continuous_const.mul eC).intervalIntegrable c d) A
  change (∫ x in c..d,χ x*R x*defect x)≤∫ x in c..d,(400*V*k^5)*E x at Q
  rw [intervalIntegral.integral_const_mul] at Q
  have k4:k^4≤V^(4/3:ℝ):=by
    have H:=Real.rpow_le_rpow (pow_nonneg kp.le 3) ku (by norm_num : (0:ℝ)≤4/3)
    rw [←Real.rpow_natCast k 3,←Real.rpow_mul kp.le] at H
    norm_num at H;exact H
  calc _≤(400*V*k^5)*(6/k):=Q.trans (mul_le_mul_of_nonneg_left Er (by positivity))
       _=2400*V*k^4:=by field_simp [kp.ne']; ring
       _≤_:=mul_le_mul_of_nonneg_left k4 (by positivity)
end KS.Stability.ForwardPhase
