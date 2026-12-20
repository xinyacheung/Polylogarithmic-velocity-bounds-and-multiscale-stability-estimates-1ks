import KS.Stability.SeparatedScales.ReceiverEdgePowers
import KS.Stability.Flanks.LocalCoarseLabels
open Set Filter
namespace KS.Stability

/-- Startup of all actual local cluster windows, at cost V² times their
isolation width each, saves 1/24000 on the macroscopic T V³ budget. -/
theorem macro_flank_startup_power {V h C N : ℝ} (V1 : 1≤V) (hp : 0<h)
    (_cp : 0≤C) (bound : N≤12*(1+4*C*V^(1/24000:ℝ))) :
    let T:=h*V^(1/6000:ℝ)
    let W:=h*V*V^(1/12000:ℝ)
    N*(V^2*W)≤12*(1+4*C)*T*V^(3-1/24000:ℝ) := by
  intro T W
  have vp:=zero_lt_one.trans_le V1
  have q:=Real.one_le_rpow V1 (by norm_num : (0:ℝ)≤1/24000)
  have pay : 0≤V^2*W:=by dsimp only [W];positivity
  have ncap : N≤12*(1+4*C)*V^(1/24000:ℝ):=by linarith only [bound,q]
  apply (mul_le_mul_of_nonneg_right ncap pay).trans_eq
  have eq : V^(1/24000:ℝ)*V^2*V*V^(1/12000:ℝ)=V^(1/6000:ℝ)*V^(3-1/24000:ℝ):=by
    conv_lhs => rw [←Real.rpow_natCast V 2,←Real.rpow_add vp];arg 1;arg 2;rw [←Real.rpow_one V]
    rw [←Real.rpow_add vp,←Real.rpow_add vp,←Real.rpow_add vp]
    congr 1;norm_num
  dsimp only [W,T];linear_combination 12*(1+4*C)*h*eq

end KS.Stability
