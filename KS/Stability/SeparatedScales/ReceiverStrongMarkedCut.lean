import KS.Stability.SeparatedScales.ReceiverStrongCutGeometry
import KS.Stability.SeparatedScales.ReceiverPowers
import KS.Stability.SeparatedScales.ReceiverLogCore
open Set Filter
namespace KS.Stability

/-- On one real clipped tube, the activated lattice point and the coarse
marker imply the whole enlarged integration interval fits in the parent
buffer. Only the genuine registration of the microscopic phase at the
isolated macro marker enters. -/
theorem separated_scale_receiver_strong_marked_cut (Γ ℓ D c d : ℝ)
    (gp : 1≤Γ) (lp : 0<ℓ) (D1 : 1≤D) (c1 : c≤1) (d1 : d≤1/3) :
    ∀ᶠ M : ℝ in atTop,let h:=(M^(-(1/3:ℝ)))^4*M^(3/4:ℝ)
    let T:=h*M^((1/2:ℝ)/3000)
    let W:=4096*Γ*(M*T)
    let rad:=h*M*M^((1/2:ℝ)/6000)
    let R:=M^(-1/3+d)
    let H:=ℓ*Real.log M
    ∀ {base width lab marker ξ k : ℝ} (i : ℤ),0≤width →
    (∀ x∈Icc base (base+width),|x-lab|≤3*W) →
    (∃ x∈Icc base (base+width),macroFlankLatticeHat R i x≠0 ∧ |x-marker|≤h*M) →
    |ξ-marker|≤rad → 0<k → M^(1-c)≤k^3 →
    let a:=(i:ℝ)*R
    let l:=min (a-2*R) (ξ-H/k)
    let u:=max (a+2*R) (ξ+H/k)
    let χ:=macroFlankLatticeHat R i
    l≤ξ-H/k ∧ ξ+H/k≤u ∧
    (∀ x∈Icc l u,|x-base|≤M^D*M) ∧
    (∀ x,x=l ∨ x=u → χ x=0 ∧ deriv χ x=0) ∧
    ∀ f : ℝ→ℝ,tsupport (fun x=>χ x*f x)⊆Icc l u := by
  let q:=7/12-(1/2:ℝ)/3000
  have qp : 0<q:=by norm_num [q]
  have cp : 0<24576*Γ:=by linarith only [gp]
  have small:=(tendsto_rpow_neg_atTop qp).eventually_lt_const (inv_pos.mpr cp)
  have pay:=separated_scale_receiver_log_core ℓ 1 1 1 0 1 lp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only [lp])
  filter_upwards [eventually_ge_atTop (6:ℝ),separated_scale_receiver_powers,small,pay] with M m6 p scale log
  intro h T W rad R H base width lab marker ξ k i w0 strip hot coupled kp floor
  have hm : 1≤M:=by linarith only [m6]
  have vp:=zero_lt_one.trans_le hm
  have he : h=M^(-7/12:ℝ):=by dsimp only [h];rw [←Real.rpow_natCast _ 4,←Real.rpow_mul vp.le,←Real.rpow_add vp];norm_num
  have te : T=M^(-q):=by dsimp only [T,q];rw [he,←Real.rpow_add vp];congr 1;ring
  have Wsmall : 6*W≤M:=by
    rw [←te] at scale
    have e : T<1/(24576*Γ):=by simpa only [one_div] using scale
    have v:=(lt_div_iff₀ cp).mp e
    have m:=mul_le_mul_of_nonneg_right v.le vp.le
    dsimp only [W];nlinarith only [m]
  have endL:=abs_le.mp (strip base ⟨le_rfl,le_add_of_nonneg_right w0⟩)
  have endR:=abs_le.mp (strip (base+width) ⟨le_add_of_nonneg_right w0,le_rfl⟩)
  have wid : width≤M:=by linarith only [endL.1,endR.2,Wsmall]
  have rp : 0<R:=Real.rpow_pos_of_pos vp _
  have r1 : R≤1:=Real.rpow_le_one_of_one_le_of_nonpos hm (by linarith only [d1])
  have K1 : 1≤M^(1-c):=Real.one_le_rpow hm (sub_nonneg.mpr c1)
  have k1 : 1≤k:=le_of_pow_le_pow_left₀ (by decide : (3:ℕ)≠0) kp.le (by simpa only [one_pow] using K1.trans floor)
  have H1 : 1≤H:=log.1
  have h4 : H≤H^4:=by simpa only [pow_one] using pow_le_pow_right₀ H1 (by decide : 1≤4)
  have Hup : H≤M:=by
    have v:=log.2.2.1
    change 1*H^4*M^(-(1:ℝ))≤1 at v
    rw [one_mul,Real.rpow_neg_one,←div_eq_mul_inv] at v
    exact h4.trans (by simpa only [one_mul] using (div_le_iff₀ vp).mp v)
  have hk : H/k≤M:=(div_le_self (zero_le_one.trans H1) k1).trans Hup
  have hsmall : h≤1/16:=p.2.2.1
  have bsmall : h*M^((1/2:ℝ)/6000)≤1/16:=p.2.2.2.2.2.2.1
  have rr : rad≤M/16:=by
    have m:=mul_le_mul_of_nonneg_right bsmall vp.le;dsimp only [rad];nlinarith only [m]
  obtain ⟨x₀,xI,hit,close⟩:=hot
  have xcut:=((macro_flank_lattice_cutoff R rp i).2.2 x₀ hit).le
  have near : |ξ-(i:ℝ)*R|≤M:=by
    have a1:=abs_sub_le ξ marker x₀
    rw [abs_sub_comm marker x₀] at a1
    have a2:=abs_sub_le ξ x₀ ((i:ℝ)*R)
    have d0:=mul_le_mul_of_nonneg_right hsmall vp.le
    linarith only [a1,a2,coupled,rr,close,d0,xcut,r1,m6]
  exact separated_scale_receiver_strong_cut_geometry m6 D1 rp r1 w0 wid kp ⟨zero_le_one.trans H1,hk⟩ i near ⟨x₀,xI,hit⟩

end KS.Stability

