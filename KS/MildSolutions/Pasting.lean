module

public import KS.Foundations.TimeShift
public import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith

/-! # A finite continuous pasting satisfying the entire autonomous mild equation -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped NNReal Topology
attribute [local instance] Classical.propDecidable

namespace KS

def terminalTime (T : ℝ≥0) : TimeInterval T := ⟨T, T.property, le_rfl⟩

theorem continuous_pasteExtension (a b : ℝ≥0) (u : Trajectory a) (z : Trajectory b)
    (hmatch : z (initialTime b) = u (terminalTime a)) :
    Continuous ((Set.Iic (a : ℝ)).piecewise (trajectoryExtend a u)
      (fun t => trajectoryExtend b z (t - (a : ℝ)))) := by
  apply Continuous.piecewise _ (continuous_trajectoryExtend a u)
    ((continuous_trajectoryExtend b z).comp (continuous_id.sub continuous_const))
  intro t ht
  have heq : t = (a : ℝ) := frontier_Iic_subset (a : ℝ) ht
  simpa only [heq, Function.comp_apply, Pi.sub_apply, id_eq, sub_self,
    trajectoryExtend_of_mem a u (a : ℝ) ⟨a.property, le_rfl⟩,
    trajectoryExtend_of_mem b z 0 ⟨le_rfl, b.property⟩,
    terminalTime, initialTime] using hmatch.symm

def pasteTrajectory (a b : ℝ≥0) (u : Trajectory a) (z : Trajectory b)
    (hmatch : z (initialTime b) = u (terminalTime a)) : Trajectory (a + b) :=
  ⟨fun t => (Set.Iic (a : ℝ)).piecewise (trajectoryExtend a u)
      (fun s => trajectoryExtend b z (s - (a : ℝ))) (t : ℝ),
    (continuous_pasteExtension a b u z hmatch).comp continuous_subtype_val⟩

theorem pasteTrajectory_left (a b : ℝ≥0) (u : Trajectory a) (z : Trajectory b)
    (hmatch : z (initialTime b) = u (terminalTime a))
    (t : TimeInterval (a + b)) (ht : (t : ℝ) ≤ (a : ℝ)) :
    pasteTrajectory a b u z hmatch t = u ⟨(t : ℝ), t.property.1, ht⟩ :=
  ((Set.Iic (a : ℝ)).piecewise_eq_of_mem (trajectoryExtend a u)
    (fun s => trajectoryExtend b z (s - (a : ℝ))) ht).trans
    (trajectoryExtend_of_mem a u t ⟨t.property.1, ht⟩)

def tailTime {a b : ℝ≥0} (t : TimeInterval (a + b)) (ht : (a : ℝ) ≤ (t : ℝ)) :
    TimeInterval b := ⟨(t : ℝ) - (a : ℝ), sub_nonneg.mpr ht,
      (sub_le_iff_le_add).mpr (t.property.2.trans_eq (add_comm (a : ℝ) (b : ℝ)))⟩

theorem pasteTrajectory_right (a b : ℝ≥0) (u : Trajectory a) (z : Trajectory b)
    (hmatch : z (initialTime b) = u (terminalTime a))
    (t : TimeInterval (a + b)) (ht : (a : ℝ) ≤ (t : ℝ)) :
    pasteTrajectory a b u z hmatch t = z (tailTime t ht) := by
  by_cases heq : (t : ℝ) = (a : ℝ)
  · rw [pasteTrajectory_left a b u z hmatch t heq.le]
    simpa only [tailTime, terminalTime, initialTime, heq, sub_self] using hmatch.symm

  · exact ((Set.Iic (a : ℝ)).piecewise_eq_of_notMem (trajectoryExtend a u)
      (fun s => trajectoryExtend b z (s - (a : ℝ)))
      (not_le.mpr (lt_of_le_of_ne ht (Ne.symm heq)))).trans
      (trajectoryExtend_of_mem b z ((t : ℝ) - (a : ℝ)) (tailTime t ht).property)

theorem pasteTrajectory_prefix (a b : ℝ≥0) (u : Trajectory a) (z : Trajectory b)
    (hmatch : z (initialTime b) = u (terminalTime a)) :
    prefixRestrict (le_add_of_nonneg_right (zero_le : (0 : ℝ≥0) ≤ b))
      (pasteTrajectory a b u z hmatch) = u :=
  ContinuousMap.ext (fun t => pasteTrajectory_left a b u z hmatch
    (prefixTime (le_add_of_nonneg_right (zero_le : (0 : ℝ≥0) ≤ b)) t) t.property.2)

theorem tailTime_shiftTime (a b : ℝ≥0) (r : TimeInterval b) :
    tailTime (shiftTime (le_refl (a + b)) r)
      (le_add_of_nonneg_right r.property.1) = r :=
  Subtype.ext (add_sub_cancel_left (a : ℝ) (r : ℝ))

theorem shiftTime_tailTime {a b : ℝ≥0} (t : TimeInterval (a + b))
    (ht : (a : ℝ) ≤ (t : ℝ)) :
    shiftTime (le_refl (a + b)) (tailTime t ht) = t :=
  Subtype.ext (add_sub_cancel (a : ℝ) (t : ℝ))

theorem pasteTrajectory_shift (a b : ℝ≥0) (u : Trajectory a) (z : Trajectory b)
    (hmatch : z (initialTime b) = u (terminalTime a)) :
    shiftTrajectory (le_refl (a + b)) (pasteTrajectory a b u z hmatch) = z := by
  apply ContinuousMap.ext
  exact fun r => (pasteTrajectory_right a b u z hmatch (shiftTime (le_refl (a + b)) r)
    (le_add_of_nonneg_right r.property.1)).trans (congrArg z (tailTime_shiftTime a b r))

theorem pasteTrajectory_initial (a b : ℝ≥0) (u : Trajectory a) (z : Trajectory b)
    (hmatch : z (initialTime b) = u (terminalTime a)) :
    pasteTrajectory a b u z hmatch (initialTime (a + b)) = u (initialTime a) :=
  pasteTrajectory_left a b u z hmatch (initialTime (a + b)) a.property

theorem pasteTrajectory_junction (a b : ℝ≥0) (u : Trajectory a) (z : Trajectory b)
    (hmatch : z (initialTime b) = u (terminalTime a)) :
    pasteTrajectory a b u z hmatch (shiftTime (le_refl (a + b)) (initialTime b)) =
      u (terminalTime a) :=
  (congrArg (fun w : Trajectory b => w (initialTime b))
    (pasteTrajectory_shift a b u z hmatch)).trans hmatch

theorem mildMap_paste_left (a b : ℝ≥0) (f : L2) (u : Trajectory a) (z : Trajectory b)
    (hmatch : z (initialTime b) = u (terminalTime a)) (hu : IsWeightedMildSolution 0 a f u)
    (t : TimeInterval (a + b)) (ht : (t : ℝ) ≤ (a : ℝ)) :
    mildMap 0 (a + b) f (pasteTrajectory a b u z hmatch) t =
      pasteTrajectory a b u z hmatch t := by
  apply (prefixRestrict_eq_iff
    (le_add_of_nonneg_right (zero_le : (0 : ℝ≥0) ≤ b)) _ _).mp _ t ht
  simpa only [prefixRestrict_mildMap, pasteTrajectory_prefix] using
    (isWeightedMildSolution_iff 0 a f u).mp hu

theorem mildMap_paste_shift (a b : ℝ≥0) (f : L2) (u : Trajectory a) (z : Trajectory b)
    (hu : IsWeightedMildSolution 0 a f u)
    (hz : IsWeightedMildSolution 0 b (u (terminalTime a)) z) (r : TimeInterval b) :
    mildMap 0 (a + b) f (pasteTrajectory a b u z (hz.initial 0 b _ z))
      (shiftTime (le_refl (a + b)) r) =
    pasteTrajectory a b u z (hz.initial 0 b _ z) (shiftTime (le_refl (a + b)) r) := by
  rw [mildMap_shift_identity (le_refl (a + b))]
  rw [mildMap_paste_left a b f u z (hz.initial 0 b _ z) hu _
    (shiftTime_initial_coe (le_refl (a + b))).le, pasteTrajectory_junction,
    ← shiftTrajectory_apply, pasteTrajectory_shift]
  simpa only [zero_mul, Real.exp_zero, one_smul] using (hz r).symm

theorem pasteTrajectory_isWeightedMildSolution (a b : ℝ≥0) (f : L2)
    (u : Trajectory a) (z : Trajectory b) (hu : IsWeightedMildSolution 0 a f u)
    (hz : IsWeightedMildSolution 0 b (u (terminalTime a)) z) :
    IsWeightedMildSolution 0 (a + b) f (pasteTrajectory a b u z (hz.initial 0 b _ z)) := by
  apply (isWeightedMildSolution_iff 0 (a + b) f _).mpr
  exact ContinuousMap.ext (fun t => if ht : (t : ℝ) ≤ (a : ℝ) then
    mildMap_paste_left a b f u z (hz.initial 0 b _ z) hu t ht else by
      simpa only [shiftTime_tailTime] using
        mildMap_paste_shift a b f u z hu hz (tailTime t (not_le.mp ht).le))

theorem pasteTrajectory_eq_of_isWeightedMildSolution (a b : ℝ≥0) (f : L2)
    (u : Trajectory a) (z : Trajectory b) (hu : IsWeightedMildSolution 0 a f u)
    (hz : IsWeightedMildSolution 0 b (u (terminalTime a)) z)
    (v : Trajectory (a + b)) (hv : IsWeightedMildSolution 0 (a + b) f v) :
    pasteTrajectory a b u z (hz.initial 0 b _ z) = v :=
  weightedMildSolution_unique 0 (a + b) f _ v
    (pasteTrajectory_isWeightedMildSolution a b f u z hu hz) hv

theorem real_pasteTrajectory (a b : ℝ≥0) (u : Trajectory a) (z : Trajectory b)
    (hmatch : z (initialTime b) = u (terminalTime a))
    (hu : RealTrajectory a u) (hz : RealTrajectory b z) :
    RealTrajectory (a + b) (pasteTrajectory a b u z hmatch) := by
  intro t
  by_cases ht : (t : ℝ) ≤ (a : ℝ)
  · simpa only [pasteTrajectory_left a b u z hmatch t ht] using
      hu ⟨(t : ℝ), t.property.1, ht⟩
  · simpa only [pasteTrajectory_right a b u z hmatch t (not_le.mp ht).le] using
      hz (tailTime t (not_le.mp ht).le)

end KS
