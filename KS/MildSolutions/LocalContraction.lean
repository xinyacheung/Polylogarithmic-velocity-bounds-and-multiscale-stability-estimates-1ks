module

public import KS.MildSolutions.LocalParameters
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The actual mild map restricted to one complete trajectory ball -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped NNReal Topology

namespace KS

abbrev InitialBall (R₀ : ℝ≥0) := Metric.closedBall (0 : L2) (R₀ : ℝ)

abbrev LocalBall (η : ℝ) (R₀ : ℝ≥0) :=
  Metric.closedBall (0 : Trajectory (localTime η R₀)) (localRadius η R₀)

def zeroLocalBall (η : ℝ) (R₀ : ℝ≥0) : LocalBall η R₀ :=
  ⟨0, Metric.mem_closedBall_self (localRadius_pos η R₀).le⟩

instance localBallNonempty (η : ℝ) (R₀ : ℝ≥0) : Nonempty (LocalBall η R₀) := ⟨zeroLocalBall η R₀⟩

instance localBallComplete (η : ℝ) (R₀ : ℝ≥0) : CompleteSpace (LocalBall η R₀) :=
  Metric.isClosed_closedBall.isComplete.completeSpace_coe

theorem norm_initialBall_le (R₀ : ℝ≥0) (f : InitialBall R₀) : ‖f.val‖ ≤ (R₀ : ℝ) := by
  simpa only [Metric.mem_closedBall, dist_zero_right] using f.property

theorem norm_localBall_le (η : ℝ) (R₀ : ℝ≥0) (u : LocalBall η R₀) : ‖u.val‖ ≤ localRadius η R₀ := by
  simpa only [Metric.mem_closedBall, dist_zero_right] using u.property

theorem norm_mildMap_on_localBall_le (η : ℝ) (R₀ : ℝ≥0) (f : InitialBall R₀) (u : LocalBall η R₀) :
    ‖mildMap η (localTime η R₀) f.val u.val‖ ≤ localRadius η R₀ := by
  have hquad : duhamelBound η (localTime η R₀) * ‖u.val‖ ^ 2 ≤ localRadius η R₀ / 4 :=
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg u.val) (norm_localBall_le η R₀ u) 2)
      (duhamelBound_nonneg η (localTime η R₀))).trans (local_quadratic_bound η R₀)
  have h := (norm_mildMap_le η (localTime η R₀) f.val u.val).trans
    (add_le_add (local_linear_bound η R₀ f.val (norm_initialBall_le R₀ f)) hquad)
  linarith [localRadius_pos η R₀]

theorem mapsTo_mildMap_localBall (η : ℝ) (R₀ : ℝ≥0) (f : InitialBall R₀) :
    Set.MapsTo (mildMap η (localTime η R₀) f.val) (LocalBall η R₀) (LocalBall η R₀) := by
  intro u hu
  simpa only [LocalBall, Metric.mem_closedBall, dist_zero_right] using norm_mildMap_on_localBall_le η R₀ f ⟨u, hu⟩

def localMildMap (η : ℝ) (R₀ : ℝ≥0) (f : InitialBall R₀) (u : LocalBall η R₀) : LocalBall η R₀ :=
  ⟨mildMap η (localTime η R₀) f.val u.val, mapsTo_mildMap_localBall η R₀ f u.property⟩

theorem localMildMap_val (η : ℝ) (R₀ : ℝ≥0) (f : InitialBall R₀) (u : LocalBall η R₀) :
    (localMildMap η R₀ f u).val = mildMap η (localTime η R₀) f.val u.val := rfl

theorem norm_mildMap_sub_on_localBall_le (η : ℝ) (R₀ : ℝ≥0) (f : InitialBall R₀)
    (u v : LocalBall η R₀) :
    ‖mildMap η (localTime η R₀) f.val u.val - mildMap η (localTime η R₀) f.val v.val‖ ≤
      (1 / 2 : ℝ) * ‖u.val - v.val‖ := by
  have h := norm_mildMap_sub_le η (localTime η R₀) f.val f.val u.val v.val
  simp only [sub_self, norm_zero, mul_zero, zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (local_lipschitz_coefficient_le_half η R₀ _ _ (norm_localBall_le η R₀ u) (norm_localBall_le η R₀ v))
    (norm_nonneg _))

theorem contracting_localMildMap (η : ℝ) (R₀ : ℝ≥0) (f : InitialBall R₀) :
    ContractingWith (1 / 2 : ℝ≥0) (localMildMap η R₀ f) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
  intro u v
  simpa only [Subtype.dist_eq, localMildMap_val, dist_eq_norm, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat] using norm_mildMap_sub_on_localBall_le η R₀ f u v

theorem dist_localMildMap_initial_le (η : ℝ) (R₀ : ℝ≥0) (f g : InitialBall R₀) (u : LocalBall η R₀) :
    dist (localMildMap η R₀ f u) (localMildMap η R₀ g u) ≤
      linearTrajectoryBound η (localTime η R₀) * ‖f.val - g.val‖ := by
  simpa only [Subtype.dist_eq, localMildMap_val, dist_eq_norm, sub_self, norm_zero, mul_zero, add_zero]
    using norm_mildMap_sub_le η (localTime η R₀) f.val g.val u.val u.val

end KS
