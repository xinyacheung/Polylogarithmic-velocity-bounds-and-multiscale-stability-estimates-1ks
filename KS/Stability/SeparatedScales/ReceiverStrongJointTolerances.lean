import KS.Stability.SeparatedScales.ReceiverLogCore
import KS.Stability.Reverse.JointMatchedScale
open Filter
namespace KS.Stability

/-- Uniform microscale allowances for all registered strong fronts on a
logarithmic core. No per-layer choice of the mother threshold is needed. -/
theorem separated_scale_receiver_strong_joint_tolerances
    {c d s decay ℓ M₀ J A B L ν : ℝ} (hc : 0≤c) (sp : 0<s)
    (s1 : s≤d-4*c/3) (s2 : s≤2*(1-c)/3)
    (wp : 0<decay) (lp : 0<ℓ) (mp : 1≤M₀) (jp : 0≤J) (ap : 0≤A)
    (bp : 0≤B) (Lp : 0≤L) (np : 0<ν) :
    ∀ᶠ M : ℝ in atTop,let H:=ℓ*Real.log M
    1≤H ∧ B*Real.exp (-(decay/2)*H)≤ν/8 ∧
    ∀ k δ η εw : ℝ,0<k → M^(1-c)≤k^3 → 0≤δ → δ≤A*M^(-s) →
      0≤η → η≤A*M^(-s) → |εw|≤A*M^(-s) →
    let es:=J*((M/M^(1-c)*(M^(-1/3+d))⁻¹)/k)
    let tol:=2*(δ+(2*(M₀+1)+1)*η)+|k⁻¹^2-εw|
    let τ:=L*tol+|εw|
    δ≤1 ∧ η≤1/2 ∧ tol≤1 ∧ es≤1 ∧ H^4*(δ+es)^2≤1 ∧ 17*H^4*τ≤ν/8 := by
  let T:=2*(A+(2*(M₀+1)+1)*A)+1+A
  let C:=1+B+T+J+(A+J)^2+17*(L*T+A)+2*A
  have t0 : 0≤T:=by dsimp only [T];positivity
  have cp : 0≤C:=by dsimp only [C];positivity
  have Cb : B≤C:=by dsimp only [C];nlinarith only [t0,jp,ap,Lp,mul_nonneg Lp t0,sq_nonneg (A+J)]
  have ct : T≤C:=by dsimp only [C];nlinarith only [bp,jp,ap,mul_nonneg Lp t0,sq_nonneg (A+J)]
  have cj : J≤C:=by dsimp only [C];nlinarith only [bp,t0,ap,mul_nonneg Lp t0,sq_nonneg (A+J)]
  have ca : 2*A≤C:=by dsimp only [C];nlinarith only [bp,t0,jp,ap,mul_nonneg Lp t0,sq_nonneg (A+J)]
  have cs : (A+J)^2≤C:=by dsimp only [C];nlinarith only [bp,t0,jp,ap,mul_nonneg Lp t0]
  have cτ : 17*(L*T+A)≤C:=by dsimp only [C];nlinarith only [bp,t0,jp,ap,sq_nonneg (A+J)]
  have tol0 : 0<min 1 (ν/8):=lt_min zero_lt_one (by positivity)
  have pay:=separated_scale_receiver_log_core ℓ decay C s 0 (min 1 (ν/8)) lp wp cp sp tol0 (mul_pos wp lp).le
  filter_upwards [eventually_ge_atTop (1:ℝ),pay] with M hm p
  intro H
  have vp:=zero_lt_one.trans_le hm
  let v:=M^(-s)
  have v0 : 0≤v:=Real.rpow_nonneg vp.le _
  have v1 : v≤1:=Real.rpow_le_one_of_one_le_of_nonpos hm (neg_nonpos.mpr sp.le)
  obtain ⟨hh,_,hpower,htail⟩:=p
  refine ⟨hh,(mul_le_mul_of_nonneg_right Cb (Real.exp_pos _).le).trans (htail.trans (min_le_right ..)),?_⟩
  intro k δ η εw kp kf δp δh ηp ηh ew es tol τ
  have ex:=reverse_joint_matched_scale (d:=d) hm hc (by linarith only [s1,sp,hc]) kp kf
  have a1 : M^(4*c/3-d)≤v:=Real.rpow_le_rpow_of_exponent_le hm (by linarith only [s1])
  have a2 : M^(-2*(1-c)/3)≤v:=Real.rpow_le_rpow_of_exponent_le hm (by linarith only [s2])
  have esh : es≤J*v:=mul_le_mul_of_nonneg_left (ex.1.trans a1) jp
  have esp : 0≤es:=by dsimp only [es];positivity
  have err:=abs_sub_le (k⁻¹^2) 0 εw
  simp only [sub_zero,zero_sub,abs_neg,abs_of_nonneg (sq_nonneg (k⁻¹))] at err
  have sc : 0≤2*(M₀+1)+1:=by linarith only [mp]
  have mu:=mul_le_mul_of_nonneg_left ηh sc
  change (2*(M₀+1)+1)*η≤(2*(M₀+1)+1)*(A*v) at mu
  change δ≤A*v at δh
  change |εw|≤A*v at ew
  have th : tol≤T*v:=by dsimp only [tol,T];nlinarith only [δh,mu,err,ex.2.trans a2,ew]
  have H1 : 1≤H^4:=one_le_pow₀ hh
  have hcv : C*v≤1:=by
    calc _ ≤ (C*H^4)*v := mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left H1 cp]) v0
         _ ≤ _ := hpower.trans (min_le_left ..)
  have av : 2*A*v≤1:=(mul_le_mul_of_nonneg_right ca v0).trans hcv
  refine ⟨by linarith only [δh,av,mul_nonneg ap v0],by linarith only [ηh,av],th.trans ((mul_le_mul_of_nonneg_right ct v0).trans hcv),esh.trans ((mul_le_mul_of_nonneg_right cj v0).trans hcv),?_,?_⟩
  · have sh : (δ+es)^2≤((A+J)*v)^2:=pow_le_pow_left₀ (add_nonneg δp esp) (by linarith only [esh,δh]) 2
    have vv : v^2≤v:=by nlinarith only [mul_le_mul_of_nonneg_left v1 v0]
    have rr:=mul_le_mul_of_nonneg_left vv (sq_nonneg (A+J))
    rw [mul_pow] at sh
    have h:=mul_le_mul_of_nonneg_left (sh.trans (rr.trans (mul_le_mul_of_nonneg_right cs v0))) (pow_nonneg (zero_le_one.trans hh) 4)
    calc _ ≤ _ := h
         _ ≤ _ := by nlinarith only [hpower.trans (min_le_left (1:ℝ) (ν/8))]
  · have h : 17*τ≤C*v:=by
      have m:=mul_le_mul_of_nonneg_left th Lp
      have m':=mul_le_mul_of_nonneg_right cτ v0
      dsimp only [τ];nlinarith only [m,m',ew]
    have g:=mul_le_mul_of_nonneg_left h (pow_nonneg (zero_le_one.trans hh) 4)
    nlinarith only [g,hpower.trans (min_le_right (1:ℝ) (ν/8))]

end KS.Stability
