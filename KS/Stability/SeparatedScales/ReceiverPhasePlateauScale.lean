import KS.Stability.SeparatedScales.ReceiverPowers
import KS.Stability.SeparatedScales.ReceiverLongWingPowers
import KS.Stability.SeparatedScales.ReceiverPhasePlateau
open Set Filter
namespace KS.Stability

/-- Uniform real dimensions of the macro fit plateau. The affine extension,
relative log core, and every physical shoulder all fit the one chosen cutoff. -/
theorem separated_scale_receiver_phase_plateau_scale {s D:ℝ} (ss:s≤1/3) (D0:0≤D) :
    ∀ᶠ M : ℝ in atTop,let h:=(M^(-(1/3:ℝ)))^4*M^(3/4:ℝ)
    let rad:=h*M*M^((1/2:ℝ)/6000)
    let R:=M^(-1/3+2/1000000:ℝ)
    let L:=M^(5/1000000:ℝ)
    let ℓ:=M^(-1/3+s)
    8≤rad ∧ 4*rad≤M^D*M ∧ h*M≤rad/2 ∧ R≤1 ∧ ℓ≤1 ∧
    ∀ k:ℝ,0<k → M^(1-(1/1000000:ℝ))/16≤k^3 → k^3≤M →
        Real.log M/k≤1 ∧ L/k≤1 := by
  have P:=separated_scale_receiver_long_wing_powers (g:=1/1000000) (b:=5/1000000) (d:=2/1000000) (q:=1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [P,separated_scale_receiver_powers,(tendsto_rpow_atTop (by norm_num : (0:ℝ)<5/12)).eventually (eventually_ge_atTop (8:ℝ)),(tendsto_rpow_atTop (by norm_num : (0:ℝ)<(1/2:ℝ)/6000)).eventually (eventually_ge_atTop (2:ℝ))] with M wing pwr large sep
  intro h rad R L ℓ
  obtain ⟨hm,_,pw⟩:=wing
  have vp:=zero_lt_one.trans_le hm
  have he : h=M^(-7/12:ℝ):=by dsimp only [h];rw [←Real.rpow_natCast _ 4,←Real.rpow_mul vp.le,←Real.rpow_add vp];norm_num
  have hmE : h*M=M^(5/12:ℝ):=by
    rw [he];calc M^(-7/12:ℝ)*M=M^(-7/12:ℝ)*M^(1:ℝ):=by rw [Real.rpow_one]
                 _ = _ :=by rw [←Real.rpow_add vp];norm_num
  have reach : h*M≤rad:=le_mul_of_one_le_right (mul_nonneg pwr.2.1.le vp.le) (Real.one_le_rpow hm (by norm_num))
  have small : h*M^((1/2:ℝ)/6000)≤1/16:=pwr.2.2.2.2.2.2.1
  have MM:=le_mul_of_one_le_left vp.le (Real.one_le_rpow hm D0)
  have R1 : R≤1:=Real.rpow_le_one_of_one_le_of_nonpos hm (by norm_num)
  refine ⟨(by rw [←hmE] at large;exact large.trans reach),?_,(by have hs:=mul_le_mul_of_nonneg_left sep (mul_nonneg pwr.2.1.le vp.le);dsimp only [rad];linarith only [hs]),R1,Real.rpow_le_one_of_one_le_of_nonpos hm (by linarith only [ss]),?_⟩
  · have v:=mul_le_mul_of_nonneg_right small vp.le
    dsimp only [rad];nlinarith only [v,MM,vp]
  · intro k kp macroAmp bound
    obtain ⟨len,_,dec,_⟩:=pw k kp macroAmp bound
    change 1*Real.log M≤k*R/3 at dec
    rw [one_mul] at dec
    exact ⟨(div_le_one kp).mpr (by nlinarith only [dec,mul_le_mul_of_nonneg_left R1 kp.le,kp]),len⟩

end KS.Stability

