import KS.Stability.SeparatedScales.ReceiverPowers
open Filter Real
namespace KS.Stability
/-- One unmatched short fragment is paid at unit logarithmic rate on
a complete receiver, for every fixed positive fraction of its long age. -/
theorem signed_macro_remainder_scale {ct Γ d κ : ℝ} (cp : 0<ct) (gp : 0≤Γ) (gap : 4/3<d-κ) :
    ∀ᶠ V : ℝ in atTop,
    let T:=(V^(-(1/3:ℝ)))^4*V^(3/4:ℝ)*V^((1/2:ℝ)/3000)
    0<T ∧ Γ*(2*V)^(4/3:ℝ)/2*T≤ct*V^(d-κ) := by
  let C:=Γ*(2:ℝ)^(4/3:ℝ)/2
  filter_upwards [separated_scale_receiver_powers,
    (tendsto_rpow_atTop (sub_pos.mpr gap)).eventually (eventually_ge_atTop (C/ct))] with V small big
  intro T
  have vp:=zero_lt_one.trans_le small.1
  have bound : C≤ct*V^(d-κ-4/3) := by
    exact (div_le_iff₀ cp).mp big |>.trans_eq (mul_comm ..)
  have total:=mul_le_mul_of_nonneg_right bound (Real.rpow_nonneg vp.le (4/3))
  rw [mul_assoc,←Real.rpow_add vp,sub_add_cancel] at total
  have tp : 0<T := small.2.2.2.1
  have ts : T≤1/16 := small.2.2.2.2.1
  have nonneg : 0≤C*V^(4/3:ℝ):=by dsimp only [C];positivity
  refine ⟨tp,?_⟩
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) vp.le]
  calc
    _ = (C*V^(4/3:ℝ))*T := by dsimp only [C];ring
    _ ≤ C*V^(4/3:ℝ) := mul_le_of_le_one_right nonneg (by linarith only [ts])
    _ ≤ _ := total
end KS.Stability
