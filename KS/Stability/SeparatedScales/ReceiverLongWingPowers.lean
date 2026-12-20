import KS.Stability.SeparatedScales.ReceiverLogCore
open Set Filter
namespace KS.Stability

/-- Macro-amplitude precision alone locates both microscopic wings
deep in the frozen tails and the two long affine anchors inside the
protected parent footprint. -/
theorem separated_scale_receiver_long_wing_powers {g b d q : ℝ} (qp : 0<q)
    (tail : g/3<d) (wide : d<b) (room : b<(1-g)/3) :
    ∀ᶠ M : ℝ in atTop,let R:=M^(-1/3+d)
    let L:=M^b
    1≤M ∧ 2*M^d≤L ∧ ∀ k : ℝ,0<k → M^(1-g)/16≤k^3 → k^3≤M →
      L/k≤1 ∧ k*R≤M^d ∧ q*Real.log M≤k*R/3 ∧ M/k^3≤16*M^g := by
  let e:=(1-g)/3
  let h:=d-g/3
  have hp : 0<h:=sub_pos.mpr tail
  have use:=separated_scale_receiver_log_core (9*q) 1 1 h 0 1 (by positivity) (by norm_num) (by norm_num) hp (by norm_num) (by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ),use,(tendsto_rpow_atTop (sub_pos.mpr wide)).eventually (eventually_ge_atTop (2:ℝ)),
    (tendsto_rpow_atTop (sub_pos.mpr room)).eventually (eventually_ge_atTop (3:ℝ))] with M hm log bigGap avail
  intro R L
  have vp:=zero_lt_one.trans_le hm
  have ext:=mul_le_mul_of_nonneg_right bigGap (Real.rpow_nonneg vp.le d)
  rw [←Real.rpow_add vp,sub_add_cancel] at ext
  refine ⟨hm,ext,?_⟩
  intro k kp lower upper
  have lo : M^e≤3*k:=by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ)≠0) (by positivity)
    rw [←Real.rpow_natCast (M^e) 3,←Real.rpow_mul vp.le,show e*(3:ℕ)=(1-g) by dsimp only [e];push_cast;ring]
    nlinarith only [lower,pow_nonneg kp.le 3]
  have hi : k≤M^(1/3:ℝ):=by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ)≠0) (Real.rpow_nonneg vp.le _)
    rw [←Real.rpow_natCast (M^(1/3:ℝ)) 3,←Real.rpow_mul vp.le];norm_num;exact upper
  have rad : 3*L≤M^e:=by
    have H:=mul_le_mul_of_nonneg_right avail (Real.rpow_nonneg vp.le b)
    rw [←Real.rpow_add vp,sub_add_cancel] at H;exact H
  have rk:=mul_le_mul_of_nonneg_right hi (Real.rpow_nonneg vp.le (-1/3+d))
  rw [←Real.rpow_add vp,show (1/3:ℝ)+(-1/3+d)=d by ring] at rk
  have rlo:=mul_le_mul_of_nonneg_right lo (Real.rpow_nonneg vp.le (-1/3+d))
  rw [←Real.rpow_add vp,show e+(-1/3+d)=h by dsimp only [h,e];ring] at rlo
  have H1:=log.1
  have H4 : (9*q)*Real.log M≤((9*q)*Real.log M)^4:=by simpa only [pow_one] using pow_le_pow_right₀ H1 (by decide : 1≤4)
  have sup:=log.2.2.1
  rw [one_mul,Real.rpow_neg vp.le,←div_eq_mul_inv,div_le_iff₀ (Real.rpow_pos_of_pos vp h),one_mul] at sup
  have num:=mul_le_mul_of_nonneg_right lower (Real.rpow_nonneg vp.le g)
  have id : M^(1-g)*M^g=M:=by rw [←Real.rpow_add vp,sub_add_cancel,Real.rpow_one]
  refine ⟨(div_le_one kp).mpr (by linarith only [rad,lo]),rk,?_,?_⟩
  · dsimp only [R];linarith only [H4.trans sup,rlo]
  · apply (div_le_iff₀ (pow_pos kp 3)).mpr
    nlinarith only [num,id]

end KS.Stability
