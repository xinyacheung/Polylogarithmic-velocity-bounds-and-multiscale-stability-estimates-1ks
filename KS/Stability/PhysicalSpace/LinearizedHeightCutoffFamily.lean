import KS.Stability.PhysicalSpace.LinearizedHeightMollifier

open Set Filter
open scoped Topology

namespace KS.Stability

private noncomputable def heightCutoffBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

/-- Fixed reference bump dilated at the physical cutoff radius. -/
noncomputable def physicalLinearizedHeightCutoff (R x : ℝ) : ℝ :=
  heightCutoffBump (R⁻¹ * x)

theorem physicalLinearizedHeightCutoff_smooth (R : ℝ) :
    ContDiff ℝ 4 (physicalLinearizedHeightCutoff R) := by
  exact (heightCutoffBump.contDiff : ContDiff ℝ 4 (heightCutoffBump : ℝ → ℝ)).comp
    ((contDiff_const (c := R⁻¹)).mul (contDiff_id : ContDiff ℝ 4 (id : ℝ → ℝ)))

private theorem heightCutoffBump_outside (x : ℝ) (hx : 2 < |x|) (n : ℕ) :
    iteratedDeriv n (heightCutoffBump : ℝ → ℝ) x = 0 := by
  have he : (heightCutoffBump : ℝ → ℝ) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    apply heightCutoffBump.zero_of_le_dist
    simpa [Real.dist_eq, heightCutoffBump] using hy.le
  rw [he.iteratedDeriv_eq n, iteratedDeriv_const]
  split <;> rfl

theorem physicalLinearizedHeightCutoff_geometry {R : ℝ} (hR : 0 < R) (x : ℝ) :
    0 ≤ physicalLinearizedHeightCutoff R x ∧ physicalLinearizedHeightCutoff R x ≤ 1 ∧
    (|x| < R → ∀ n : ℕ, iteratedDeriv n (physicalLinearizedHeightCutoff R) x =
      if n = 0 then 1 else 0) ∧
    (2 * R < |x| → ∀ n : ℕ, iteratedDeriv n (physicalLinearizedHeightCutoff R) x = 0) := by
  have hscale : |R⁻¹ * x| = |x| / R := by
    rw [abs_mul, abs_inv, abs_of_pos hR, div_eq_mul_inv, mul_comm]
  have hderiv (n : ℕ) :
      iteratedDeriv n (physicalLinearizedHeightCutoff R) x =
        R⁻¹ ^ n * iteratedDeriv n (heightCutoffBump : ℝ → ℝ) (R⁻¹ * x) :=
    congrFun (iteratedDeriv_comp_const_mul heightCutoffBump.contDiff R⁻¹) x
  refine ⟨heightCutoffBump.nonneg, heightCutoffBump.le_one, ?_, ?_⟩
  · intro hx n
    have hm : R⁻¹ * x ∈ Metric.ball 0 heightCutoffBump.rIn := by
      change dist (R⁻¹ * x) 0 < 1
      rw [Real.dist_eq, sub_zero, hscale]
      exact (div_lt_iff₀ hR).mpr (by simpa using hx)
    rw [hderiv, (heightCutoffBump.eventuallyEq_one_of_mem_ball hm).iteratedDeriv_eq n]
    change R⁻¹ ^ n * iteratedDeriv n (fun _ : ℝ => (1 : ℝ)) (R⁻¹ * x) = _
    cases n <;> simp [iteratedDeriv_const]
  · intro hx n
    have hx' : 2 < |R⁻¹ * x| := by
      rw [hscale]
      exact (lt_div_iff₀ hR).mpr hx
    rw [hderiv, heightCutoffBump_outside _ hx', mul_zero]

/-- Every nonzero derivative order through four is bounded by the same
physical O(1/R) cutoff cap. -/
theorem physicalLinearizedHeightCutoff_derivative_cap :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (R x : ℝ) (n : ℕ), 1 ≤ R → 1 ≤ n → n ≤ 4 →
      |iteratedDeriv n (physicalLinearizedHeightCutoff R) x| ≤ B/R := by
  have hlocal (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ x, |iteratedDeriv n (heightCutoffBump : ℝ → ℝ) x| ≤ C := by
    have hc : Continuous (iteratedDeriv n (heightCutoffBump : ℝ → ℝ)) :=
      ContDiff.continuous_iteratedDeriv n (heightCutoffBump.contDiff : ContDiff ℝ n (heightCutoffBump : ℝ → ℝ)) le_rfl
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
      hc.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
    by_cases hx : x ∈ Icc (-2 : ℝ) 2
    · exact (by simpa only [Real.norm_eq_abs] using hC x hx : _ ≤ C).trans (le_max_left _ _)
    · have hnot : 2 < |x| := by
        rw [← not_le, abs_le]
        exact hx
      rw [heightCutoffBump_outside x hnot, abs_zero]
      exact le_max_right _ _
  choose C hC hC' using hlocal
  let B := C 1 + C 2 + C 3 + C 4
  have hB : 0 ≤ B := by dsimp [B]; linarith [hC 1, hC 2, hC 3, hC 4]
  refine ⟨B,hB, fun R x n hR hn hn4 => ?_⟩
  have hCB : C n ≤ B := by
    interval_cases n <;> dsimp [B] <;> linarith [hC 1, hC 2, hC 3, hC 4]
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hRi : 0 ≤ R⁻¹ := inv_nonneg.mpr hR0.le
  have hRi1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  have hp : R⁻¹ ^ n ≤ R⁻¹ := by
    simpa only [pow_one] using (pow_le_pow_of_le_one hRi hRi1 hn)
  have he :
      iteratedDeriv n (physicalLinearizedHeightCutoff R) x =
        R⁻¹ ^ n * iteratedDeriv n (heightCutoffBump : ℝ → ℝ) (R⁻¹ * x) :=
    congrFun (iteratedDeriv_comp_const_mul heightCutoffBump.contDiff R⁻¹) x
  rw [he, abs_mul, abs_of_nonneg (pow_nonneg hRi _), div_eq_mul_inv, mul_comm B]
  exact mul_le_mul hp ((hC' n _).trans hCB) (abs_nonneg _) hRi


end KS.Stability
