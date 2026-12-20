import KS.Stability.Reverse.JointLocalMacroDeepDichotomy
import KS.Stability.DeepWings.ActualCoarseStrideChoice
open Filter Set
namespace KS.Stability

/-- All short scales are selected before the receiver and its large age.
The stride saves more than the exponent lost by the target energy. -/
theorem separated_scale_receiver_powers :
    ∀ᶠ V : ℝ in atTop,
    let r:=V^(-(1/3:ℝ))
    let h:=r^4*V^(3/4:ℝ)
    let T:=h*V^((1/2:ℝ)/3000)
    let b:=h*V^((1/2:ℝ)/6000)
    1≤V ∧ 0<h ∧ h≤1/16 ∧ 0<T ∧ T≤1/16 ∧ 0<b ∧ b≤1/16 ∧
    ∃ m : ℕ,0<m ∧ V^((1/12000:ℝ)/2)/2≤(m:ℝ) ∧ (m:ℝ)≤V^((1/12000:ℝ)/2) ∧
      (m:ℝ)≤V^(1/12000-1/1000000:ℝ)/32 ∧ V^(3/10000000000+2/10000000000:ℝ)≤(m:ℝ) := by
  let e : ℝ:=3/10000000000+2/10000000000
  have sm (q : ℝ) (neg : q<0) : ∀ᶠ V : ℝ in atTop,V^q≤1/16 := by
    filter_upwards [eventually_gt_atTop (0:ℝ),
      (tendsto_rpow_atTop (neg_pos.mpr neg)).eventually (eventually_ge_atTop (16:ℝ))] with V vp big
    rw [←neg_neg q,Real.rpow_neg vp.le,one_div]; exact inv_anti₀ (by norm_num) big
  filter_upwards [eventually_ge_atTop (1:ℝ),sm (-7/12) (by norm_num),
    sm (-7/12+(1/2)/3000) (by norm_num),sm (-7/12+(1/2)/6000) (by norm_num),
    actual_deep_wing_coarse_stride_choice (u:=1/12000) (θ:=1/1000000) (by norm_num) (by norm_num),
    (tendsto_rpow_atTop (show 0<(1/12000:ℝ)/2-e by norm_num [e])).eventually (eventually_ge_atTop (2:ℝ))]
    with V V1 hs ts bs stride gain
  intro r h T b
  have vp:=zero_lt_one.trans_le V1
  have he : h=V^(-7/12:ℝ) := by
    dsimp only [h,r];rw [←Real.rpow_natCast _ 4,←Real.rpow_mul vp.le,←Real.rpow_add vp];norm_num
  have te : T=V^(-7/12+(1/2)/3000:ℝ) := by dsimp only [T];rw [he,Real.rpow_add vp]
  have be : b=V^(-7/12+(1/2)/6000:ℝ) := by dsimp only [b];rw [he,Real.rpow_add vp]
  obtain ⟨m,mp,ml,mh,mb⟩:=stride
  have saving:=mul_le_mul_of_nonneg_right gain (Real.rpow_nonneg vp.le e)
  rw [←Real.rpow_add vp,sub_add_cancel] at saving
  exact ⟨V1,he.symm ▸ Real.rpow_pos_of_pos vp _,he.symm ▸ hs,te.symm ▸ Real.rpow_pos_of_pos vp _,
    te.symm ▸ ts,be.symm ▸ Real.rpow_pos_of_pos vp _,be.symm ▸ bs,m,mp,ml,mh,mb,
    ((le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by simpa only [mul_comm] using saving)).trans ml⟩

end KS.Stability
