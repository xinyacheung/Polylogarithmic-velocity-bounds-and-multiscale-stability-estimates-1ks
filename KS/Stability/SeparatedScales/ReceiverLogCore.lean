import KS.Stability.SeparatedScales.ReceiverStrongShoulders
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Set Filter
namespace KS.Stability

/-- A fixed logarithmic core simultaneously absorbs its fourth moment
of every power-small fitting error, the spectral tail, and a prescribed
polynomial shoulder threshold. -/
theorem separated_scale_receiver_log_core (L κ C s b ν : ℝ) (Lp : 0<L) (kp : 0<κ)
    (cp : 0≤C) (sp : 0<s) (np : 0<ν) (far : b≤κ*L) :
    ∀ᶠ V : ℝ in atTop,let H:=L*Real.log V
      1≤H ∧ b*Real.log V≤κ*H ∧ C*H^4*V^(-s)≤ν ∧ C*Real.exp (-(κ/2)*H)≤ν := by
  let a:=ν/((C+1)*L^4)
  have ap : 0<a:=by dsimp only [a];positivity
  have lp:=isLittleO_log_rpow_rpow_atTop 4 sp
  have hh:=Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1/L))
  have gp : 0<(κ/2)*L:=by positivity
  have small:=(tendsto_rpow_neg_atTop gp).eventually_lt_const (by positivity : 0<ν/(C+1))
  filter_upwards [eventually_ge_atTop (1:ℝ),lp.bound ap,hh,small] with V V1 logp logh ex
  intro H
  have vp:=zero_lt_one.trans_le V1
  have ln:=Real.log_nonneg V1
  have r1:=Real.rpow_nonneg vp.le s
  change ‖(Real.log V)^(4:ℝ)‖≤a*‖V^s‖ at logp
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg ln _),abs_of_nonneg r1] at logp
  norm_num only [Real.rpow_ofNat] at logp
  have pay:=mul_le_mul_of_nonneg_right logp (Real.rpow_nonneg vp.le (-s))
  rw [mul_assoc,←Real.rpow_add vp,add_neg_cancel,Real.rpow_zero,mul_one] at pay
  have tpay:=mul_le_mul_of_nonneg_left pay (show 0≤(C+1)*L^4 by positivity)
  have val : (C+1)*L^4*a=ν:=by dsimp only [a];field_simp
  rw [val] at tpay
  have sh : (1/L)*L≤Real.log V*L:=mul_le_mul_of_nonneg_right logh Lp.le
  rw [div_mul_cancel₀ _ Lp.ne'] at sh
  refine ⟨by simpa only [H,mul_comm L] using sh,?_,?_,?_⟩
  · have F:=mul_le_mul_of_nonneg_right far ln
    dsimp only [H];linarith only [F]
  · have extra:=mul_nonneg (mul_nonneg (pow_nonneg Lp.le 4) (pow_nonneg ln 4)) (Real.rpow_nonneg vp.le (-s))
    dsimp only [H];linarith only [tpay,extra]
  · have ecur : Real.exp (-(κ/2)*H)=V^(-((κ/2)*L)) := by rw [Real.rpow_def_of_pos vp];congr 1;dsimp only [H];ring
    rw [ecur]
    have ec:=(lt_div_iff₀ (by positivity : 0<C+1)).mp ex
    linarith only [ec,Real.rpow_nonneg vp.le (-((κ/2)*L))]

end KS.Stability
