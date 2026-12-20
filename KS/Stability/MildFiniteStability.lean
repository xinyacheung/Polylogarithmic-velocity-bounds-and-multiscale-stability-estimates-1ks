module

public import KS.Stability.MildShortStability
public import KS.MildSolutions.GlobalMildSolution
public import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Fixed-window slope stability and the actual real initial-data map -/

@[expose] public section
noncomputable section
open scoped NNReal

namespace KS

/-- A step count chosen from the fixed grid, before either initial datum is supplied. -/
def finiteComparisonSteps (T R : ℝ≥0) : ℕ :=
  Classical.choose (continuationGrid_reaches T (localTime 0 (finiteComparisonRadius T R))
    (localTime_pos 0 (finiteComparisonRadius T R)))

theorem continuationGrid_finiteComparisonSteps (T R : ℝ≥0) :
    continuationGrid T (localTime 0 (finiteComparisonRadius T R))
      (finiteComparisonSteps T R) = T :=
  Classical.choose_spec (continuationGrid_reaches T (localTime 0 (finiteComparisonRadius T R))
    (localTime_pos 0 (finiteComparisonRadius T R)))

def finiteMildLipschitzConstant (T R : ℝ≥0) : ℝ :=
  finiteMildShortFactor T R ^ finiteComparisonSteps T R

theorem one_le_finiteMildLipschitzConstant (T R : ℝ≥0) :
    1 ≤ finiteMildLipschitzConstant T R :=
  one_le_pow₀ (one_le_finiteMildShortFactor T R)

theorem norm_mild_sub_le_finiteMildLipschitzConstant (T R : ℝ≥0) (f g : L2)
    (u v : Trajectory T) (hf : ‖f‖ ≤ (R : ℝ)) (hg : ‖g‖ ≤ (R : ℝ))
    (hu : IsWeightedMildSolution 0 T f u) (hv : IsWeightedMildSolution 0 T g v)
    (hrealU : RealTrajectory T u) (hrealV : RealTrajectory T v) :
    ‖u - v‖ ≤ finiteMildLipschitzConstant T R * ‖f - g‖ := by
  let τ := localTime 0 (finiteComparisonRadius T R)
  let K := finiteMildShortFactor T R
  have hK : 1 ≤ K := one_le_finiteMildShortFactor T R
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hgrid : ∀ n : ℕ, ∀ t : TimeInterval T,
      (t : ℝ) ≤ (continuationGrid T τ n : ℝ) → ‖u t - v t‖ ≤ K ^ n * ‖f - g‖ := by
    intro n
    induction n with
    | zero =>
      intro t ht
      rw [continuationGrid_zero] at ht
      have ht₀ : t = initialTime T := Subtype.ext (le_antisymm ht t.property.1)
      rw [ht₀, hu.initial 0 T f u, hv.initial 0 T g v, pow_zero, one_mul]
    | succ n ih =>
      intro t ht
      let a := continuationGrid T τ n
      by_cases hta : (t : ℝ) ≤ (a : ℝ)
      · exact (ih t hta).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hK (Nat.le_succ n)) (norm_nonneg _))
      · let d := continuationStep T τ n
        have hstep : a + d = continuationGrid T τ (n + 1) := continuationGrid_add_step T τ n
        have had : a + d ≤ T := hstep.trans_le (continuationGrid_le T τ (n + 1))
        have hsum : (a : ℝ) + (d : ℝ) = (continuationGrid T τ (n + 1) : ℝ) :=
          congrArg (fun s : ℝ≥0 => (s : ℝ)) hstep
        let r : TimeInterval d := ⟨(t : ℝ) - (a : ℝ), sub_nonneg.mpr (le_of_not_ge hta), by
          linarith⟩
        have hshift : shiftTime had r = t := by
          apply Subtype.ext
          change (a : ℝ) + ((t : ℝ) - (a : ℝ)) = (t : ℝ)
          ring
        have hleft : ‖u (shiftTime had (initialTime d)) - v (shiftTime had (initialTime d))‖ ≤
            K ^ n * ‖f - g‖ := ih _ (shiftTime_initial_coe had).le
        have hshort := norm_shiftTrajectory_sub_le T R f g u v hf hg hu hv hrealU hrealV had
          (continuationStep_le T τ n)
        calc
          ‖u t - v t‖ ≤ ‖shiftTrajectory had u - shiftTrajectory had v‖ := by
            simpa only [ContinuousMap.sub_apply, shiftTrajectory_apply, hshift] using
              norm_trajectory_apply_le d (shiftTrajectory had u - shiftTrajectory had v) r
          _ ≤ K * ‖u (shiftTime had (initialTime d)) - v (shiftTime had (initialTime d))‖ := hshort
          _ ≤ K * (K ^ n * ‖f - g‖) := mul_le_mul_of_nonneg_left hleft hK0
          _ = K ^ (n + 1) * ‖f - g‖ := by
            rw [pow_succ, ← mul_assoc, mul_comm K (K ^ n)]
  apply (ContinuousMap.norm_le _ (mul_nonneg
    (zero_le_one.trans (one_le_finiteMildLipschitzConstant T R)) (norm_nonneg _))).mpr
  intro t
  have ht : (t : ℝ) ≤ (continuationGrid T τ (finiteComparisonSteps T R) : ℝ) :=
    t.property.2.trans_eq (congrArg (fun s : ℝ≥0 => (s : ℝ))
      (continuationGrid_finiteComparisonSteps T R)).symm
  exact hgrid (finiteComparisonSteps T R) t ht

abbrev RealL2 := {f : L2 // star f = f}

def finiteSlopeSolutionMap (T : ℝ≥0) (f : RealL2) : Trajectory T :=
  globalRestriction T (globalSolution f.val f.property)

theorem norm_finiteSlopeSolutionMap_sub_le (T R : ℝ≥0) (f g : RealL2)
    (hf : ‖f.val‖ ≤ (R : ℝ)) (hg : ‖g.val‖ ≤ (R : ℝ)) :
    ‖finiteSlopeSolutionMap T f - finiteSlopeSolutionMap T g‖ ≤
      finiteMildLipschitzConstant T R * ‖f.val - g.val‖ :=
  norm_mild_sub_le_finiteMildLipschitzConstant T R f.val g.val _ _ hf hg
    (globalSolution_isWeightedMildSolution f.val f.property T)
    (globalSolution_isWeightedMildSolution g.val g.property T)
    (real_globalRestriction_globalSolution f.val f.property T)
    (real_globalRestriction_globalSolution g.val g.property T)

theorem lipschitzOnWith_finiteSlopeSolutionMap (T R : ℝ≥0) :
    LipschitzOnWith (Real.toNNReal (finiteMildLipschitzConstant T R)) (finiteSlopeSolutionMap T)
      {f : RealL2 | ‖f.val‖ ≤ (R : ℝ)} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro f hf g hg
  rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _
    (zero_le_one.trans (one_le_finiteMildLipschitzConstant T R))]
  exact norm_finiteSlopeSolutionMap_sub_le T R f g hf hg

theorem locallyLipschitz_finiteSlopeSolutionMap (T : ℝ≥0) :
    LocallyLipschitz (finiteSlopeSolutionMap T) := by
  intro f
  let R : ℝ≥0 := ⟨‖f.val‖ + 1, add_nonneg (norm_nonneg _) zero_le_one⟩
  refine ⟨_, _, Metric.closedBall_mem_nhds f (by norm_num : (0 : ℝ) < 1),
    (lipschitzOnWith_finiteSlopeSolutionMap T R).mono ?_⟩
  intro g hg
  have hdist : ‖g.val - f.val‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm] using hg
  change ‖g.val‖ ≤ ‖f.val‖ + 1
  calc
    ‖g.val‖ = ‖(g.val - f.val) + f.val‖ := by rw [sub_add_cancel]
    _ ≤ ‖g.val - f.val‖ + ‖f.val‖ := norm_add_le _ _
    _ ≤ ‖f.val‖ + 1 := by linarith

theorem continuous_finiteSlopeSolutionMap (T : ℝ≥0) : Continuous (finiteSlopeSolutionMap T) :=
  (locallyLipschitz_finiteSlopeSolutionMap T).continuous

end KS
