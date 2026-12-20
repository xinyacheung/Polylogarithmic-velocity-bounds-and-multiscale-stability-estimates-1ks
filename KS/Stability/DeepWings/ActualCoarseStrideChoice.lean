import KS.Stability.DeepWings.ActualCoarseMeasuredMargin
open Set Filter
namespace KS.Stability

/-- Pick one actual integer stride before the background and the
window. It stays below the source mature-fiber count and its coarsened
sampling error still fits the true two-flank estimate. -/
theorem actual_deep_wing_coarse_stride_choice {u θ : ℝ} (up : 0<u) (ht : θ<u/2) :
    ∀ᶠ V : ℝ in atTop,∃ m : ℕ,0<m ∧ V^(u/2)/2≤(m:ℝ) ∧
      (m:ℝ)≤V^(u/2) ∧ (m:ℝ)≤V^(u-θ)/32 := by
  have up' : 0<u/2 := by positivity
  have gap : 0<u/2-θ := sub_pos.mpr ht
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop up').eventually (eventually_ge_atTop (2:ℝ)),
    (tendsto_rpow_atTop gap).eventually (eventually_ge_atTop (32:ℝ))] with V V1 big sep
  have vp := zero_lt_one.trans_le V1
  let m := ⌊V^(u/2)⌋₊
  have mm : (m:ℝ)≤V^(u/2) := Nat.floor_le (Real.rpow_nonneg vp.le _)
  have old : V^(u/2) < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have small : V^(u/2)/2≤(m:ℝ) := by linarith only [old,big]
  have mp : 0<m := by
    have H : (0:ℝ)<m := lt_of_lt_of_le (by positivity) small
    exact_mod_cast H
  have broad := mul_le_mul_of_nonneg_right sep (Real.rpow_nonneg vp.le (u/2))
  rw [←Real.rpow_add vp,show u/2-θ+u/2=u-θ by ring] at broad
  exact ⟨m,mp,small,mm,mm.trans ((le_div_iff₀ (by norm_num : (0:ℝ)<32)).mpr (by linarith only [broad]))⟩

end KS.Stability
