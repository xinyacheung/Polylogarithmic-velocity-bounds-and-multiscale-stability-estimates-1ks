module

public import KS.MildSolutions.HeightDuhamel
public import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Differences of the actual quadratic height integral on a fixed time window -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped NNReal

namespace KS

theorem norm_heightDuhamelPositiveLag_sub_le (T : ℝ≥0) (u v : Trajectory T)
    (t : TimeInterval T) (r : {r : ℝ // 0 < r}) (hrt : r.val ≤ (t : ℝ)) :
    ‖heightDuhamelPositiveLag T u t r - heightDuhamelPositiveLag T v t r‖ ≤
      (smoothingConstant0 * Real.exp ((1 / 2 : ℝ) * (T : ℝ)) * (‖u‖ + ‖v‖) * ‖u - v‖) *
        r.val ^ (-(1 / 8 : ℝ)) := by
  let s := (t : ℝ) - r.val
  let f := trajectoryExtend T u s
  let g := trajectoryExtend T v s
  have hdiff : ‖f - g‖ ≤ ‖u - v‖ := norm_trajectoryExtend_le T (u - v) s
  have hprod : ‖productL1 f f - productL1 g g‖ ≤ (‖u‖ + ‖v‖) * ‖u - v‖ :=
    (norm_productL1_square_sub_le f g).trans
      (mul_le_mul (add_le_add (norm_trajectoryExtend_le T u s) (norm_trajectoryExtend_le T v s))
        hdiff (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hexp : Real.exp ((1 / 2 : ℝ) * r.val) ≤ Real.exp ((1 / 2 : ℝ) * (T : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hrt.trans t.property.2) (by norm_num))
  have hpow := Real.rpow_nonneg r.property.le (-(1 / 8 : ℝ))
  let E := endpoint0 0 (positiveTimeOfReal r).val (positiveTimeOfReal r).property
  change ‖E (productL1 f f) - E (productL1 g g)‖ ≤ _
  rw [← E.map_sub]
  calc
    _ ≤ smoothingConstant0 * Real.exp ((1 / 2 : ℝ) * r.val) *
        r.val ^ (-(1 / 8 : ℝ)) * ‖productL1 f f - productL1 g g‖ := by
      simpa only [E, positiveTimeOfReal, NNReal.toReal, sub_zero] using
        norm_endpoint0_apply_le 0 (positiveTimeOfReal r).val (positiveTimeOfReal r).property
          (productL1 f f - productL1 g g)
    _ ≤ smoothingConstant0 * Real.exp ((1 / 2 : ℝ) * (T : ℝ)) *
        r.val ^ (-(1 / 8 : ℝ)) * ((‖u‖ + ‖v‖) * ‖u - v‖) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp smoothingConstant0_pos.le) hpow)
        hprod (norm_nonneg _) (mul_nonneg (mul_nonneg smoothingConstant0_pos.le (Real.exp_nonneg _)) hpow)
    _ = _ := by ring

theorem norm_heightDuhamelValue_sub_le (T : ℝ≥0) (u v : Trajectory T) (t : TimeInterval T) :
    ‖heightDuhamelValue T u t - heightDuhamelValue T v t‖ ≤ (8 / 7 : ℝ) * smoothingConstant0 *
      Real.exp ((1 / 2 : ℝ) * (T : ℝ)) * (‖u‖ + ‖v‖) * ‖u - v‖ * (t : ℝ) ^ (7 / 8 : ℝ) := by
  let C := smoothingConstant0 * Real.exp ((1 / 2 : ℝ) * (T : ℝ)) * (‖u‖ + ‖v‖) * ‖u - v‖
  rw [heightDuhamelValue_eq_lagIntegral T u t, heightDuhamelValue_eq_lagIntegral T v t,
    ← intervalIntegral.integral_sub (intervalIntegrable_heightDuhamelLagBase T u t)
      (intervalIntegrable_heightDuhamelLagBase T v t)]
  calc
    _ ≤ ∫ r : ℝ in 0..(t : ℝ), C * r ^ (-(1 / 8 : ℝ)) :=
      intervalIntegral.norm_integral_le_of_norm_le t.property.1
        (Eventually.of_forall fun r hr => by
          rw [heightDuhamelLagBase_of_pos T u t r hr.1, heightDuhamelLagBase_of_pos T v t r hr.1]
          exact norm_heightDuhamelPositiveLag_sub_le T u v t ⟨r, hr.1⟩ hr.2)
        ((intervalIntegrable_heightSingularPower 0 t).const_mul C)
    _ = _ := by
      have hkernel := integral_heightSingularPower (timeNNReal t)
      change (∫ r : ℝ in 0..(t : ℝ), r ^ (-(1 / 8 : ℝ))) =
        (8 / 7 : ℝ) * (t : ℝ) ^ (7 / 8 : ℝ) at hkernel
      rw [intervalIntegral.integral_const_mul, hkernel]
      dsimp [C]
      ring

theorem norm_heightDuhamelTrajectory_sub_le (T : ℝ≥0) (u v : Trajectory T) :
    ‖heightDuhamelTrajectory T u - heightDuhamelTrajectory T v‖ ≤
      heightDuhamelBound T * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  have hnorms := add_nonneg (norm_nonneg u) (norm_nonneg v)
  apply (ContinuousMap.norm_le _
    (mul_nonneg (mul_nonneg (heightDuhamelBound_nonneg T) hnorms) (norm_nonneg _))).mpr
  intro t
  rw [ContinuousMap.sub_apply, heightDuhamelTrajectory_apply, heightDuhamelTrajectory_apply]
  refine (norm_heightDuhamelValue_sub_le T u v t).trans ?_
  calc
    _ ≤ (8 / 7 : ℝ) * smoothingConstant0 * Real.exp ((1 / 2 : ℝ) * (T : ℝ)) *
        (‖u‖ + ‖v‖) * ‖u - v‖ * (T : ℝ) ^ (7 / 8 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow t.property.1 t.property.2 (by norm_num))
        (mul_nonneg (mul_nonneg
          (mul_nonneg (mul_nonneg (by norm_num) smoothingConstant0_pos.le) (Real.exp_nonneg _))
          hnorms) (norm_nonneg _))
    _ = _ := by unfold heightDuhamelBound; ring

theorem locallyLipschitz_heightDuhamelTrajectory (T : ℝ≥0) :
    LocallyLipschitz (heightDuhamelTrajectory T) := by
  intro w
  let R := ‖w‖ + 1
  let K := heightDuhamelBound T * (2 * R)
  have hK : 0 ≤ K := mul_nonneg (heightDuhamelBound_nonneg T)
    (mul_nonneg (by norm_num) (add_nonneg (norm_nonneg _) zero_le_one))
  refine ⟨Real.toNNReal K, Metric.closedBall w 1,
    Metric.closedBall_mem_nhds w (by norm_num), LipschitzOnWith.of_dist_le_mul ?_⟩
  have hnorm (z : Trajectory T) (hz : z ∈ Metric.closedBall w 1) : ‖z‖ ≤ R := by
    have hdist : ‖z - w‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
    calc
      ‖z‖ = ‖(z - w) + w‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - w‖ + ‖w‖ := norm_add_le _ _
      _ ≤ R := by dsimp [R]; linarith
  intro u hu v hv
  simp only [dist_eq_norm, Real.coe_toNNReal _ hK]
  exact (norm_heightDuhamelTrajectory_sub_le T u v).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith [hnorm u hu, hnorm v hv]) (heightDuhamelBound_nonneg T))
      (norm_nonneg _))

theorem continuous_heightDuhamelTrajectory (T : ℝ≥0) :
    Continuous (heightDuhamelTrajectory T) :=
  (locallyLipschitz_heightDuhamelTrajectory T).continuous

end KS
