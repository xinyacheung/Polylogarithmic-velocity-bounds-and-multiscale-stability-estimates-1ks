import KS.Stability.JointWalls.ShallowNativePair
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Uniform large-amplitude Schur separation for the actual grid width
and duration chosen by the physical shallow/deep alternative. Its additive
logarithmic margin is paid by the same radius for every active block. -/
theorem joint_wall_grid_economy {κ d ct cx Γ : ℝ} (hd : 1≤d) (hκ : κ≤1)
    (cxpos : 0<cx) (ratio : 16*Γ*ct≤cx) :
    ∀ᶠ V : ℝ in atTop,
    let h:=V^d
    let T:=ct*h*V^(-κ)
    let W:=cx*h*V^(1-κ)
    let k:=(2*V)^(1/3:ℝ)
    1≤k ∧ k^3=2*V ∧ 8≤W ∧ Γ*k^4*T+Real.log 2≤k*(W/4) ∧ 8*Γ*k^4*T≤k*W := by
  have powpos : 0<d+(1-κ) := by linarith only [hd,hκ]
  filter_upwards [eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop powpos).eventually (eventually_ge_atTop (8/cx))] with V v1 big
  intro h T W k
  have vp := zero_lt_one.trans_le v1
  have base : 1≤2*V := by linarith only [v1]
  have kp : 1≤k := Real.one_le_rpow base (by norm_num)
  have cube : k^3=2*V := by
    dsimp only [k]
    rw [←Real.rpow_natCast ((2*V)^(1/3:ℝ)) 3,←Real.rpow_mul (by positivity)]
    norm_num
  have width : 8≤W := by
    have H := (div_le_iff₀ cxpos).mp big
    dsimp only [W,h]
    rw [mul_assoc,←Real.rpow_add vp]
    linarith only [H]
  have e := mul_le_mul_of_nonneg_right ratio (mul_pos (mul_pos (Real.rpow_pos_of_pos vp d) vp) (Real.rpow_pos_of_pos vp (-κ))).le
  have fee : 8*Γ*k^4*T≤k*W := by
    have f := mul_le_mul_of_nonneg_left e (zero_le_one.trans kp)
    dsimp only [W,h,T]
    rw [show k^4=k*(2*V) by rw [pow_succ,cube];ring,sub_eq_add_neg,Real.rpow_add vp,Real.rpow_one]
    nlinarith only [f]
  have room : 8≤k*W := width.trans (le_mul_of_one_le_left (by linarith only [width]) kp)
  have log : Real.log 2≤1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  exact ⟨kp,cube,width,by nlinarith only [room,fee,log],fee⟩
end KS.Stability