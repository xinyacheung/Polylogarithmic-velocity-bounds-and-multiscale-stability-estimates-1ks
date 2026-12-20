module

public import KS.Energy.EnergyEstimates
public import KS.MildSolutions.MildUniqueness
public import KS.Foundations.TimeShift

/-! # Short-time comparison of actual real mild trajectories on a common energy ball -/

@[expose] public section
noncomputable section
open scoped NNReal

namespace KS

/-- A single energy radius for all real trajectories with initial norm at most R. -/
def finiteComparisonRadius (T R : ℝ≥0) : ℝ≥0 :=
  ⟨Real.exp ((T : ℝ) / 4) * (R : ℝ), mul_nonneg (Real.exp_pos _).le R.property⟩

theorem finiteComparisonRadius_coe (T R : ℝ≥0) :
    (finiteComparisonRadius T R : ℝ) = Real.exp ((T : ℝ) / 4) * (R : ℝ) := rfl

theorem norm_mild_apply_le_finiteComparisonRadius (T R : ℝ≥0) (f : L2) (u : Trajectory T)
    (hf : ‖f‖ ≤ (R : ℝ)) (hu : IsWeightedMildSolution 0 T f u) (hreal : RealTrajectory T u)
    (t : TimeInterval T) : ‖u t‖ ≤ (finiteComparisonRadius T R : ℝ) := by
  have htime : Real.exp ((1 / 4 : ℝ) * (t : ℝ)) ≤ Real.exp ((T : ℝ) / 4) := by
    apply Real.exp_le_exp.mpr
    linarith [t.property.2]
  have h := hu.norm_le_exp 0 T f u hreal t
  rw [sub_zero] at h
  exact h.trans (mul_le_mul htime hf (norm_nonneg _) (Real.exp_pos _).le)

theorem norm_mild_le_finiteComparisonRadius (T R : ℝ≥0) (f : L2) (u : Trajectory T)
    (hf : ‖f‖ ≤ (R : ℝ)) (hu : IsWeightedMildSolution 0 T f u) (hreal : RealTrajectory T u) :
    ‖u‖ ≤ (finiteComparisonRadius T R : ℝ) :=
  (u.norm_le (finiteComparisonRadius T R).property).mpr
    (norm_mild_apply_le_finiteComparisonRadius T R f u hf hu hreal)

theorem shiftTrajectory_eq_prefix_localSolution (M : ℝ≥0) {a d T : ℝ≥0}
    (had : a + d ≤ T) (hd : d ≤ localTime 0 M) (f : L2) (u : Trajectory T)
    (hu : IsWeightedMildSolution 0 T f u)
    (hfa : ‖u (shiftTime had (initialTime d))‖ ≤ (M : ℝ)) :
    shiftTrajectory had u =
      prefixRestrict hd (localSolution 0 M ⟨u (shiftTime had (initialTime d)), by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hfa⟩) := by
  let fa : InitialBall M := ⟨u (shiftTime had (initialTime d)), by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hfa⟩
  exact weightedMildSolution_unique 0 d fa.val _ _ (hu.shift_zero had f u)
    ((localSolution_isWeightedMildSolution 0 M fa).prefix 0 hd fa.val (localSolution 0 M fa))

/-- The local parameter comparison factor at the common energy radius. -/
def finiteMildShortFactor (T R : ℝ≥0) : ℝ :=
  2 * linearTrajectoryBound 0 (localTime 0 (finiteComparisonRadius T R))

theorem one_le_finiteMildShortFactor (T R : ℝ≥0) : 1 ≤ finiteMildShortFactor T R := by
  have h : 1 ≤ linearTrajectoryBound 0 (localTime 0 (finiteComparisonRadius T R)) :=
    Real.one_le_exp (mul_nonneg (abs_nonneg _) (localTime 0 (finiteComparisonRadius T R)).property)
  unfold finiteMildShortFactor
  linarith

theorem norm_shiftTrajectory_sub_le (T R : ℝ≥0) (f g : L2) (u v : Trajectory T)
    (hf : ‖f‖ ≤ (R : ℝ)) (hg : ‖g‖ ≤ (R : ℝ))
    (hu : IsWeightedMildSolution 0 T f u) (hv : IsWeightedMildSolution 0 T g v)
    (hrealU : RealTrajectory T u) (hrealV : RealTrajectory T v)
    {a d : ℝ≥0} (had : a + d ≤ T) (hd : d ≤ localTime 0 (finiteComparisonRadius T R)) :
    ‖shiftTrajectory had u - shiftTrajectory had v‖ ≤
      finiteMildShortFactor T R *
        ‖u (shiftTime had (initialTime d)) - v (shiftTime had (initialTime d))‖ := by
  let M := finiteComparisonRadius T R
  let t₀ := shiftTime had (initialTime d)
  have hfa : ‖u t₀‖ ≤ (M : ℝ) :=
    norm_mild_apply_le_finiteComparisonRadius T R f u hf hu hrealU t₀
  have hga : ‖v t₀‖ ≤ (M : ℝ) :=
    norm_mild_apply_le_finiteComparisonRadius T R g v hg hv hrealV t₀
  let fa : InitialBall M := ⟨u t₀, by simpa only [Metric.mem_closedBall, dist_zero_right] using hfa⟩
  let ga : InitialBall M := ⟨v t₀, by simpa only [Metric.mem_closedBall, dist_zero_right] using hga⟩
  have hU : shiftTrajectory had u = prefixRestrict hd (localSolution 0 M fa) :=
    shiftTrajectory_eq_prefix_localSolution M had hd f u hu hfa
  have hV : shiftTrajectory had v = prefixRestrict hd (localSolution 0 M ga) :=
    shiftTrajectory_eq_prefix_localSolution M had hd g v hv hga
  rw [hU, hV, ← prefixRestrict_sub]
  exact (norm_prefixRestrict_le hd _).trans (norm_localSolution_sub_le 0 M fa ga)

end KS
