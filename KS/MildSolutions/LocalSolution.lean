module

public import KS.MildSolutions.LocalContraction
import Mathlib.Tactic.NormNum

/-!
# Local weighted mild solutions on one common interval

These are continuous L² trajectories satisfying the actual integral equation.
Uniqueness below is restricted to the prescribed trajectory ball. No weak PDE
correspondence, global continuation, or height solution is asserted here.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped NNReal Topology

namespace KS

def IsWeightedMildSolution (η : ℝ) (T : ℝ≥0) (f : L2) (u : Trajectory T) : Prop :=
  ∀ t : TimeInterval T, u t = evolution η (timeNNReal t) f -
    ∫ s : ℝ in 0..(t : ℝ), duhamelOriginalIntegrand η T u u t s

theorem isWeightedMildSolution_iff (η : ℝ) (T : ℝ≥0) (f : L2) (u : Trajectory T) :
    IsWeightedMildSolution η T f u ↔ mildMap η T f u = u := by
  constructor
  · intro h
    exact ContinuousMap.ext (fun t => (mildMap_apply η T f u t).trans (h t).symm)
  · intro h t
    exact (congrArg (fun v : Trajectory T => v t) h).symm.trans (mildMap_apply η T f u t)

def localFixedPoint (η : ℝ) (R₀ : ℝ≥0) (f : InitialBall R₀) : LocalBall η R₀ :=
  (contracting_localMildMap η R₀ f).fixedPoint (localMildMap η R₀ f)

def localSolution (η : ℝ) (R₀ : ℝ≥0) (f : InitialBall R₀) : Trajectory (localTime η R₀) :=
  (localFixedPoint η R₀ f).val

theorem norm_localSolution_le (η : ℝ) (R₀ : ℝ≥0) (f : InitialBall R₀) :
    ‖localSolution η R₀ f‖ ≤ localRadius η R₀ := norm_localBall_le η R₀ (localFixedPoint η R₀ f)

theorem localSolution_fixedPoint (η : ℝ) (R₀ : ℝ≥0) (f : InitialBall R₀) :
    mildMap η (localTime η R₀) f.val (localSolution η R₀ f) = localSolution η R₀ f := by
  exact congrArg Subtype.val (contracting_localMildMap η R₀ f).fixedPoint_isFixedPt.eq

theorem localSolution_isWeightedMildSolution (η : ℝ) (R₀ : ℝ≥0) (f : InitialBall R₀) :
    IsWeightedMildSolution η (localTime η R₀) f.val (localSolution η R₀ f) :=
  (isWeightedMildSolution_iff η _ _ _).mpr (localSolution_fixedPoint η R₀ f)

theorem localSolution_initial (η : ℝ) (R₀ : ℝ≥0) (f : InitialBall R₀) :
    localSolution η R₀ f (initialTime (localTime η R₀)) = f.val := by
  simpa only [mildMap_initial] using
    (congrArg (fun u : Trajectory (localTime η R₀) => u (initialTime (localTime η R₀)))
      (localSolution_fixedPoint η R₀ f)).symm

theorem localSolution_integral (η : ℝ) (R₀ : ℝ≥0) (f : InitialBall R₀)
    (t : TimeInterval (localTime η R₀)) :
    localSolution η R₀ f t = evolution η (timeNNReal t) f.val -
      ∫ s : ℝ in 0..(t : ℝ), duhamelOriginalIntegrand η (localTime η R₀)
        (localSolution η R₀ f) (localSolution η R₀ f) t s :=
  localSolution_isWeightedMildSolution η R₀ f t

theorem intervalIntegrable_localSolution_integrand (η : ℝ) (R₀ : ℝ≥0) (f : InitialBall R₀)
    (t : TimeInterval (localTime η R₀)) :
    IntervalIntegrable (duhamelOriginalIntegrand η (localTime η R₀)
      (localSolution η R₀ f) (localSolution η R₀ f) t) volume 0 (t : ℝ) :=
  intervalIntegrable_duhamelOriginalIntegrand η (localTime η R₀) _ _ t

theorem localSolution_unique_in_ball (η : ℝ) (R₀ : ℝ≥0) (f : InitialBall R₀)
    (u : Trajectory (localTime η R₀)) (hu : ‖u‖ ≤ localRadius η R₀)
    (hfixed : mildMap η (localTime η R₀) f.val u = u) : u = localSolution η R₀ f := by
  have hmem : u ∈ LocalBall η R₀ := by
    simpa only [LocalBall, Metric.mem_closedBall, dist_zero_right] using hu
  have hsub : Function.IsFixedPt (localMildMap η R₀ f) (⟨u, hmem⟩ : LocalBall η R₀) :=
    Subtype.ext hfixed
  exact congrArg Subtype.val ((contracting_localMildMap η R₀ f).fixedPoint_unique hsub)

theorem localSolution_unique_of_integral (η : ℝ) (R₀ : ℝ≥0) (f : InitialBall R₀)
    (u : Trajectory (localTime η R₀)) (hu : ‖u‖ ≤ localRadius η R₀)
    (hmild : IsWeightedMildSolution η (localTime η R₀) f.val u) : u = localSolution η R₀ f :=
  localSolution_unique_in_ball η R₀ f u hu ((isWeightedMildSolution_iff η _ _ _).mp hmild)

theorem isClosed_realTrajectory (T : ℝ≥0) : IsClosed {u : Trajectory T | RealTrajectory T u} := by
  simp only [RealTrajectory, Set.ofPred_forall]
  exact isClosed_iInter (fun t => isClosed_eq
    (continuous_star_L2.comp (continuous_eval_const t)) (continuous_eval_const t))

theorem real_zeroTrajectory (T : ℝ≥0) : RealTrajectory T (0 : Trajectory T) := by
  intro t
  simpa only [ContinuousMap.zero_apply, conjugationL2_apply] using conjugationL2.map_zero

theorem real_localSolution (η : ℝ) (R₀ : ℝ≥0) (f : InitialBall R₀) (hf : star f.val = f.val) :
    RealTrajectory (localTime η R₀) (localSolution η R₀ f) := by
  have hclosed : IsClosed {u : LocalBall η R₀ | RealTrajectory (localTime η R₀) u.val} :=
    (isClosed_realTrajectory (localTime η R₀)).preimage continuous_subtype_val
  have hmaps : Set.MapsTo (localMildMap η R₀ f)
      {u : LocalBall η R₀ | RealTrajectory (localTime η R₀) u.val}
      {u : LocalBall η R₀ | RealTrajectory (localTime η R₀) u.val} :=
    fun u hu => real_mildMap η (localTime η R₀) f.val u.val hf hu
  exact hclosed.mem_of_tendsto
    ((contracting_localMildMap η R₀ f).tendsto_iterate_fixedPoint (zeroLocalBall η R₀))
    (Eventually.of_forall fun n => hmaps.iterate n (real_zeroTrajectory (localTime η R₀)))

theorem localSolution_ae_im_eq_zero (η : ℝ) (R₀ : ℝ≥0) (f : InitialBall R₀) (hf : star f.val = f.val) :
    ∀ t, ∀ᵐ x : ℝ, (localSolution η R₀ f t x).im = 0 :=
  (realTrajectory_iff_ae_im_eq_zero _ _).mp (real_localSolution η R₀ f hf)

theorem norm_localSolution_sub_le (η : ℝ) (R₀ : ℝ≥0) (f g : InitialBall R₀) :
    ‖localSolution η R₀ f - localSolution η R₀ g‖ ≤
      2 * linearTrajectoryBound η (localTime η R₀) * ‖f.val - g.val‖ := by
  have h := (contracting_localMildMap η R₀ f).fixedPoint_lipschitz_in_map
    (contracting_localMildMap η R₀ g) (dist_localMildMap_initial_le η R₀ f g)
  norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h
  simpa only [localSolution, localFixedPoint, Subtype.dist_eq, dist_eq_norm, div_div_eq_mul_div,
    div_one, mul_assoc, mul_left_comm, mul_comm] using h

theorem lipschitz_localSolution (η : ℝ) (R₀ : ℝ≥0) :
    LipschitzWith (Real.toNNReal (2 * linearTrajectoryBound η (localTime η R₀))) (localSolution η R₀) := by
  apply LipschitzWith.of_dist_le'
  intro f g
  simpa only [Subtype.dist_eq, dist_eq_norm] using norm_localSolution_sub_le η R₀ f g

theorem continuous_localSolution (η : ℝ) (R₀ : ℝ≥0) : Continuous (localSolution η R₀) :=
  (lipschitz_localSolution η R₀).continuous

theorem exists_uniform_localMildSolution (η : ℝ) (R₀ : ℝ≥0) :
    ∃ T : ℝ≥0, 0 < T ∧ T ≤ 1 ∧ ∀ f : L2, ‖f‖ ≤ (R₀ : ℝ) →
      ∃ u : Trajectory T, ‖u‖ ≤ localRadius η R₀ ∧ IsWeightedMildSolution η T f u ∧
        u (initialTime T) = f := by
  refine ⟨localTime η R₀, localTime_pos η R₀, localTime_le_one η R₀, ?_⟩
  intro f hf
  have hmem : f ∈ InitialBall R₀ := by
    simpa only [InitialBall, Metric.mem_closedBall, dist_zero_right] using hf
  exact ⟨localSolution η R₀ ⟨f, hmem⟩, norm_localSolution_le η R₀ ⟨f, hmem⟩,
    localSolution_isWeightedMildSolution η R₀ ⟨f, hmem⟩, localSolution_initial η R₀ ⟨f, hmem⟩⟩

end KS
