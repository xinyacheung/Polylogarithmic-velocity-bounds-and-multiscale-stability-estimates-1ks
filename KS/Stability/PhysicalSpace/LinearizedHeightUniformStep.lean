import KS.Stability.PhysicalSpace.LinearizedHeight

open Filter
open scoped NNReal Topology

namespace KS.Stability

/-- A single short-step bound before the start time, mesh, or initial primitive is chosen. -/
theorem exists_uniform_physical_linearized_step (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (b : ℝ≥0) :
    ∃ d : ℝ≥0, 0 < d ∧ d ≤ 1 ∧ ∀ s ≤ b, ∀ T ≤ d,
      2 * duhamelBound 0 T * ‖shiftedKSHeightSlope φ₀ hφ s T‖ ≤ 1 / 2 := by
  let B : ℝ := Real.exp ((1 / 4 : ℝ) * ((b + 1 : ℝ≥0) : ℝ)) * ‖h1D1 φ₀‖

  have hlim : Tendsto (fun T => 2 * duhamelBound 0 T * B) (𝓝 (0 : ℝ≥0)) (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ((tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_duhamelBound_zero 0)).mul_const B
  obtain ⟨ε, hε, hbound⟩ := Metric.eventually_nhds_iff.mp
    (hlim.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let d : ℝ≥0 := ⟨min (ε / 2) 1, (lt_min (half_pos hε) zero_lt_one).le⟩
  have hd : 0 < d := lt_min (half_pos hε) zero_lt_one
  have hd₁ : d ≤ 1 := show min (ε / 2) (1 : ℝ) ≤ 1 from min_le_right _ _
  refine ⟨d, hd, hd₁, ?_⟩
  intro s hsb T hTd
  have hTb : T ≤ 1 := hTd.trans hd₁
  have hdist : dist T 0 < ε := by
    change dist (T : ℝ) 0 < ε
    have hTlt : (T : ℝ) < ε := (show (T : ℝ) ≤ min (ε / 2) 1 from hTd).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hε))
    rw [Real.dist_eq, sub_zero]
    exact abs_lt.mpr ⟨(neg_lt_zero.mpr hε).trans_le T.property, hTlt⟩
  have hnorm : ‖shiftedKSHeightSlope φ₀ hφ s T‖ ≤ B := by
    apply ((shiftedKSHeightSlope φ₀ hφ s T).norm_le_of_nonempty).2
    intro t
    have ht : timeNNReal t ≤ 1 := t.property.2.trans hTb
    exact norm_h1D1_globalHeight_le_exp_of_le φ₀ hφ (b + 1) (s + timeNNReal t)
      (add_le_add hsb ht)
  exact (mul_le_mul_of_nonneg_left hnorm (mul_nonneg (by norm_num)
    (duhamelBound_nonneg 0 T))).trans (hbound hdist).le


end KS.Stability

