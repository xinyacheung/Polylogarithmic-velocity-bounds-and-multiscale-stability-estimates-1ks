import KS.Stability.Estimates.SignedMacroPhysicalWidth
import KS.Stability.SeparatedScales.ReceiverPowers
open Filter Real
namespace KS.Stability
/-- The actual coarse observation duration absorbs all fixed Schur fees,
including the logarithm per window, with the frozen target exponents. -/
theorem signed_macro_scale_budget (Γ F : ℝ) (g₁ : 1≤Γ) (fee : 0≤F) :
    ∀ᶠ V : ℝ in atTop,
    let h:=(V^(-(1/3:ℝ)))^4*V^(3/4:ℝ)
    let T:=h*V^((1/2:ℝ)/3000)
    let η:=V^(4/3-3/10000000000-2*(1/10000000000):ℝ)/512
    let gain:=η/8*T
    let W:=4096*Γ*(V*T)
    let ℓ:=W/4
    ∀ k : ℝ,1≤k → k^3=2*V →
      1≤W ∧ 0<ℓ ∧ 0≤gain ∧ 2*Real.log 18≤gain ∧
      Γ*k^4*T+gain+Real.log 2≤k*ℓ ∧
      1032*k^4*T≤k*W ∧ 8*Γ*k^4*T≤k*W ∧
      9*(Real.exp (-gain)+F*Real.exp (-(k*W)/16))≤Real.exp (-gain/2) := by
  let e : ℝ:=4/3-3/10000000000-2*(1/10000000000)
  let q : ℝ:= -7/12+(1/2)/3000
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (show 0<e+q by norm_num [e,q])).eventually
      (eventually_ge_atTop (4096*max (2*Real.log 18) (Real.log (1+F))))] with V V1 big
  intro h T η gain W ℓ k k1 cube
  have vp:=zero_lt_one.trans_le V1
  have kp:=zero_lt_one.trans_le k1
  have hpow : h=V^(-7/12:ℝ) := by
    dsimp only [h];rw [←Real.rpow_natCast _ 4,←Real.rpow_mul vp.le,←Real.rpow_add vp];norm_num
  have tpow : T=V^q := by dsimp only [T,q];rw [hpow,Real.rpow_add vp]
  have tp : 0<T:=tpow ▸ Real.rpow_pos_of_pos vp _
  have geq : gain=V^(e+q)/4096 := by
    change V^e/512/8*T=V^(e+q)/4096
    rw [tpow, Real.rpow_add vp e q];ring
  have gg : max (2*Real.log 18) (Real.log (1+F))≤gain := by rw [geq]; exact (le_div_iff₀ (by norm_num : (0:ℝ)<4096)).mpr (by simpa only [mul_comm] using big)
  have width : 1≤W := by
    have H:=Real.one_le_rpow V1 (show 0≤1+q by norm_num [q])
    rw [Real.rpow_add vp,Real.rpow_one,←tpow] at H
    dsimp only [W];nlinarith only [H,g₁,mul_le_mul_of_nonneg_right g₁ (mul_nonneg vp.le tp.le)]
  have gp : 0≤gain:=geq ▸ div_nonneg (Real.rpow_nonneg vp.le _) (by norm_num)
  have hyd : V^(4/3:ℝ)≤k^4 := by
    have P:=Real.rpow_le_rpow vp.le (show V≤k^3 by rw [cube];linarith) (by norm_num : (0:ℝ)≤4/3)
    rw [←Real.rpow_natCast k 3,←Real.rpow_mul kp.le] at P
    norm_num at P
    exact P
  have small := (Real.rpow_le_rpow_of_exponent_le V1 (show e≤4/3 by norm_num [e])).trans hyd
  have econ : gain≤Γ*k^4*T := by
    change V^e/512/8*T≤Γ*k^4*T
    apply mul_le_mul_of_nonneg_right _ tp.le
    have H : V^e/512/8≤V^e:=by
      have epos:=Real.rpow_nonneg vp.le e
      generalize V^e=y at epos ⊢
      linarith only [epos]
    exact H.trans (small.trans (le_mul_of_one_le_left (pow_nonneg kp.le 4) g₁))
  have large:=(le_max_left ..).trans gg
  exact ⟨width,div_pos (zero_lt_one.trans_le width) (by norm_num),gp,large,
    signed_macro_physical_width vp.le tp.le k1 cube g₁ fee ((le_max_right ..).trans (gg.trans econ)) econ large⟩

end KS.Stability
