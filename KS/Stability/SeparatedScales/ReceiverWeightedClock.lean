import KS.Stability.DeepWings.ActualNativeCoarseClockPower
import KS.Stability.SeparatedScales.ReceiverPowers
open Set Filter
namespace KS.Stability

/-- After the strong-amplitude loss the native stride clock still gains
more than the complete target exponent. The threshold absorbs any fixed
normalization before choosing a background, grid or receiving interval. -/
theorem separated_scale_receiver_clock_weighted (K F ζ : ℝ) (saving : ζ+(3/10000000000+2/10000000000:ℝ)<1/24000-1/1000000) (Kp : 0<K) (Fp : 0≤F) :
    ∀ᶠ V : ℝ in atTop,∀ {h T L W ρ A m N B : ℝ},
    0<h → 0≤W → 0≤ρ → T=h*V^(2*(1/12000:ℝ)) → T≤2*L →
    N≤K*V^(1/12000:ℝ) → W≤K*h*V^(1+1/12000:ℝ) →
    ρ*T≤K*h*V^(1+1/12000:ℝ) →
    V^(1/24000:ℝ)/K≤m → V^(1-1/1000000:ℝ)/K≤A → 0≤B →
    m*(A*B)≤N*(W+T*(W/L+ρ)) → F*V^(ζ+(3/10000000000+2/10000000000:ℝ))*B≤T := by
  let e : ℝ:=ζ+(3/10000000000+2/10000000000)
  let q : ℝ:=1/1000000-1/24000
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (show 0< -(e+q) by dsimp [e,q];linarith only [saving])).eventually (eventually_ge_atTop (F*(4*K^4)))]
    with V V1 big
  intro h T L W ρ A m N B hp Wp rp age long num width offset fiber strong Bp bound
  have vp:=zero_lt_one.trans_le V1
  have Tp : 0<T := by rw [age];exact mul_pos hp (Real.rpow_pos_of_pos vp _)
  have cut:=actual_deep_wing_native_coarse_clock_power (u:=1/12000) (θ:=1/1000000) (ν:=1/24000)
    V1 hp Kp Wp rp age long num width offset fiber strong Bp bound
  change B≤4*K^4*T*V^q at cut
  have m1:=mul_le_mul_of_nonneg_right big (Real.rpow_nonneg vp.le (e+q))
  rw [←Real.rpow_add vp,neg_add_cancel,Real.rpow_zero] at m1
  change F*V^e*B≤T
  calc
    _ ≤ F*V^e*(4*K^4*T*V^q) := mul_le_mul_of_nonneg_left cut (mul_nonneg Fp (Real.rpow_nonneg vp.le _))
    _ = (F*(4*K^4)*V^(e+q))*T := by rw [Real.rpow_add vp e q];ring
    _ ≤ T := mul_le_of_le_one_left Tp.le m1

end KS.Stability
