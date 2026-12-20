import KS.Stability.SeparatedScales.ReceiverWeightedClock
open Set MeasureTheory Filter
namespace KS.Stability

theorem separated_scale_receiver_weight_price {V C ζ T B : ℝ} (vp : 0<V)
    (pay : (2048*C)*V^(ζ+(3/10000000000+2/10000000000:ℝ))*B≤T) :
    (V^ζ*(C*V^(4/3:ℝ)/2))*B ≤ (V^(4/3-(3/10000000000+2/10000000000):ℝ)/512)/8*T := by
  let e : ℝ:=3/10000000000+2/10000000000
  have eq : V^(4/3-e)*V^(ζ+e)=V^ζ*V^(4/3:ℝ) := by
    rw [←Real.rpow_add vp,←Real.rpow_add vp];congr 1;ring
  have pp:=mul_le_mul_of_nonneg_left pay (show 0≤V^(4/3-e)/4096 by positivity)
  change V^ζ*(C*V^(4/3:ℝ)/2)*B≤V^(4/3-e)/512/8*T
  change _*(2048*C*V^(ζ+e)*B)≤_ at pp
  calc
    _ = V^(4/3-e)/4096*(2048*C*V^(ζ+e)*B) := by linear_combination -(C*B/2)*eq
    _ ≤ _ := by convert pp using 1; ring

theorem separated_scale_receiver_two_flank_saving :
    4*(2/1000000:ℝ)+(3/10000000000+2/10000000000)<1/24000-1/1000000 := by norm_num

end KS.Stability
