import KS.Stability.SeparatedScales.SeparatedShellCost
import KS.Stability.Estimates.RateRecursion
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- The same physical observation frame works on the true old and new
windows when the supporting slope moves by at most the parent amplitude. -/
theorem joint_wall_stopped_drift (U old obs V : ℝ) (bound : |U-old|≤V) (frame : |obs-old|≤V) :
    |U-obs|≤2*V := by
  calc
    _ ≤ |U-old|+|old-obs| := abs_sub_le _ _ _
    _ ≤ _ := by rw [abs_sub_comm old obs]; linarith only [bound,frame]

/-- At the C1 stopping scales W/H=(cx/ct)V. One choice of large ratio
absorbs the entire positive time exponent, even after changing observed
frame by the true parent-amplitude amount. -/
theorem joint_wall_stopped_shell_price (V D α ct cx h B C : ℝ)
    (hV : 1≤V) (_ht : 0<ct) (ratio : 2064*ct≤cx)
    (hb : 0≤B) (_hc : 0≤C)
    (Wfloor : 1≤cx*V^(D+1-α)) (receiver : h≤3*(cx*V^(D+1-α))/4) :
    let k := (2*V)^((3:ℝ)⁻¹)
    let T := ct*V^(D-α)
    let W := cx*V^(D+1-α)
    1≤k ∧ k^3=2*V ∧
    78*((6+k)*(B/W)+2*(C/W^2))*Real.exp (129*k^4*T-k*(W-h))≤
      11232*(max B C)*Real.exp (-(k*W)/16) := by
  intro k T W
  have vpos : 0<V := zero_lt_one.trans_le hV
  have hk : 1≤k := Real.one_le_rpow (by linarith only [hV]) (by positivity)
  have hcub : k^3=2*V := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  have power : V^(D+1-α)=V^(D-α)*V := by
    rw [show D+1-α=(D-α)+1 by ring,Real.rpow_add vpos,Real.rpow_one]
  have sep : 1032*k^4*T≤k*W := by
    change 1032*k^4*(ct*V^(D-α))≤k*(cx*V^(D+1-α))
    rw [power,show k^4=k*k^3 by ring,hcub]
    have H := mul_le_mul_of_nonneg_right ratio (show 0≤k*V^(D-α)*V by positivity)
    linarith only [H]
  have KK : 0≤max B C := hb.trans (le_max_left ..)
  have Wpos : 0<W := zero_lt_one.trans_le Wfloor
  refine ⟨hk,hcub,?_⟩
  apply le_trans _ (separated_shell_cost k W T (max B C) hk Wfloor KK sep)
  apply mul_le_mul _ (Real.exp_le_exp.mpr _) (Real.exp_pos _).le (by positivity)
  · gcongr <;> first | exact le_max_left .. | exact le_max_right ..
  · apply sub_le_sub_left
    exact mul_le_mul_of_nonneg_left (by linarith only [receiver]) (zero_le_one.trans hk)
end KS.Stability
