module

public import KS.Semigroup.EndpointSemigroup
public import KS.MildSolutions.MildUniqueness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Propagation of the actual history integral and restart at a finite time -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped NNReal Topology

namespace KS

def elapsedTime {T : ℝ≥0} (a t : TimeInterval T) (hat : (a : ℝ) ≤ (t : ℝ)) : ℝ≥0 :=
  ⟨(t : ℝ) - (a : ℝ), sub_nonneg.mpr hat⟩

theorem elapsedTime_add {T : ℝ≥0} (a t : TimeInterval T) (hat : (a : ℝ) ≤ (t : ℝ)) :
    elapsedTime a t hat + timeNNReal a = timeNNReal t :=
  Subtype.ext (sub_add_cancel (t : ℝ) (a : ℝ))

theorem intervalIntegrable_duhamelOriginal_subinterval (η : ℝ) (T : ℝ≥0)
    (u v : Trajectory T) (t : TimeInterval T) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ (t : ℝ)) :
    IntervalIntegrable (duhamelOriginalIntegrand η T u v t) volume a b := by
  apply (intervalIntegrable_duhamelOriginalIntegrand η T u v t).mono_set
  rw [Set.uIcc_of_le hab, Set.uIcc_of_le t.property.1]
  exact Set.Icc_subset_Icc ha hbt

theorem evolution_duhamelOriginalIntegrand (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (a t : TimeInterval T) (hat : (a : ℝ) ≤ (t : ℝ))
    (s : ℝ) (hs : s ∈ Set.Ioo 0 (a : ℝ)) :
    evolution η (elapsedTime a t hat) (duhamelOriginalIntegrand η T u v a s) =
      duhamelOriginalIntegrand η T u v t s := by
  have hmem : s ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨hs.1.le, hs.2.le.trans a.property.2⟩
  rw [duhamelOriginalIntegrand_of_mem η T u v a s hmem hs.2,
    duhamelOriginalIntegrand_of_mem η T u v t s hmem (hs.2.trans_le hat),
    ContinuousLinearMap.map_smul_of_tower]
  have htime : elapsedTime a t hat + (positiveTimeOfReal ⟨(a : ℝ) - s, sub_pos.mpr hs.2⟩).val =
      (positiveTimeOfReal ⟨(t : ℝ) - s, sub_pos.mpr (hs.2.trans_le hat)⟩).val :=
    Subtype.ext (sub_add_sub_cancel (t : ℝ) (a : ℝ) s)
  simp only [evolution_endpoint1, htime]

theorem evolution_duhamel_history (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (a t : TimeInterval T) (hat : (a : ℝ) ≤ (t : ℝ)) :
    evolution η (elapsedTime a t hat) (duhamelValue η T u v a) =
      ∫ s : ℝ in 0..(a : ℝ), duhamelOriginalIntegrand η T u v t s := by
  rw [duhamelValue_eq_originalIntegral,
    ← (evolution η (elapsedTime a t hat)).intervalIntegral_comp_comm
      (intervalIntegrable_duhamelOriginalIntegrand η T u v a)]
  exact intervalIntegral.integral_congr_Ioo_of_le a.property.1
    (fun s hs => evolution_duhamelOriginalIntegrand η T u v a t hat s hs)

theorem evolution_linearTrajectory_elapsed (η : ℝ) (T : ℝ≥0) (f : L2)
    (a t : TimeInterval T) (hat : (a : ℝ) ≤ (t : ℝ)) :
    evolution η (elapsedTime a t hat) (linearTrajectory η T f a) = linearTrajectory η T f t := by
  simp only [linearTrajectory_apply, ← evolution_add_apply, elapsedTime_add]

theorem mildMap_restart_identity (η : ℝ) (T : ℝ≥0) (f : L2) (u : Trajectory T)
    (a t : TimeInterval T) (hat : (a : ℝ) ≤ (t : ℝ)) :
    mildMap η T f u t = evolution η (elapsedTime a t hat) (mildMap η T f u a) -
      ∫ s : ℝ in (a : ℝ)..(t : ℝ), duhamelOriginalIntegrand η T u u t s := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_duhamelOriginal_subinterval η T u u t 0 a le_rfl a.property.1 hat)
    (intervalIntegrable_duhamelOriginal_subinterval η T u u t a t a.property.1 hat le_rfl)
  change linearTrajectory η T f t - duhamelValue η T u u t =
    evolution η (elapsedTime a t hat) (linearTrajectory η T f a - duhamelValue η T u u a) - _
  rw [map_sub, evolution_linearTrajectory_elapsed, evolution_duhamel_history,
    duhamelValue_eq_originalIntegral, ← hsplit]
  abel

theorem IsWeightedMildSolution.restart (η : ℝ) (T : ℝ≥0) (f : L2) (u : Trajectory T)
    (hu : IsWeightedMildSolution η T f u)
    (a t : TimeInterval T) (hat : (a : ℝ) ≤ (t : ℝ)) :
    u t = evolution η (elapsedTime a t hat) (u a) -
      ∫ s : ℝ in (a : ℝ)..(t : ℝ), duhamelOriginalIntegrand η T u u t s := by
  simpa only [(isWeightedMildSolution_iff η T f u).mp hu] using
    mildMap_restart_identity η T f u a t hat

end KS
