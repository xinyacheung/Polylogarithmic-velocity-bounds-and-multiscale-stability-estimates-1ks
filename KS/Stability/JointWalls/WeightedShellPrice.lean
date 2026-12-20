import KS.Stability.JointWalls.StoppedShellPrice
open Set Filter MeasureTheory
namespace KS.Stability
/-- Absorb an arbitrary true graph prefactor and physical time rate into
the buffer chosen once at C1. The factor 129 is not used as a putative
bound for the nonzero ancestor evolution. -/
theorem joint_wall_weighted_shell_price {V d ct cx h k P Γ K : ℝ} (vpos : 1≤V)
    (_ht : 0<ct) (ratio : 16*Γ*ct≤cx) (hk : 1≤k) (amp : k^3=2*V) (pref : 0≤P) (hK : 0≤K)
    (wide : 1≤cx*V^(d+1)) (core : h≤3*(cx*V^(d+1))/4) :
    let T := ct*V^d
    let W := cx*V^(d+1)
    P*((6+k)*(K/W)+2*(K/W^2))*Real.exp (Γ*k^4*T-k*(W-h))≤
      144*P*K*Real.exp (-(k*W)/16) := by
  intro T W
  have v0 : 0<V := zero_lt_one.trans_le vpos
  have k0 := zero_le_one.trans hk
  have width : W=cx*V^d*V := by dsimp only [W]; rw [Real.rpow_add v0,Real.rpow_one]; ring
  have sep : 1032*k^4*(Γ*T/129)≤k*W := by
    have H := mul_le_mul_of_nonneg_right ratio (show 0≤k*V^d*V by positivity)
    rw [width,show k^4=k*(2*V) by rw [pow_succ,amp];ring]
    dsimp only [T]
    linarith only [H]
  have native := separated_shell_cost k W (Γ*T/129) K hk wide hK sep
  rw [show 129*k^4*(Γ*T/129)=Γ*k^4*T by ring] at native
  have tail : Real.exp (Γ*k^4*T-k*(W-h))≤Real.exp (Γ*k^4*T-k*(W/4)) := by
    apply Real.exp_le_exp.mpr
    apply sub_le_sub_left
    exact mul_le_mul_of_nonneg_left (by linarith only [core] : W/4≤W-h) k0
  have coeff : 0≤P*((6+k)*(K/W)+2*(K/W^2)) := by have : 0<W := zero_lt_one.trans_le wide; positivity
  apply (mul_le_mul_of_nonneg_left tail coeff).trans
  nlinarith only [mul_le_mul_of_nonneg_left native pref]
end KS.Stability
