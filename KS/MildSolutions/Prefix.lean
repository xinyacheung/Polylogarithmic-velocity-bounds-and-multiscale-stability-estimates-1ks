module

public import KS.MildSolutions.LocalSolution

/-! # Restriction of actual trajectories and mild solutions to a time prefix -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped NNReal Topology

namespace KS

def prefixTime {b T : ℝ≥0} (hb : b ≤ T) : C(TimeInterval b, TimeInterval T) :=
  ⟨fun t => ⟨t.val, t.property.1, t.property.2.trans hb⟩,
    continuous_subtype_val.subtype_mk _⟩

def prefixRestrict {b T : ℝ≥0} (hb : b ≤ T) (u : Trajectory T) : Trajectory b :=
  u.comp (prefixTime hb)

theorem prefixRestrict_apply {b T : ℝ≥0} (hb : b ≤ T) (u : Trajectory T)
    (t : TimeInterval b) : prefixRestrict hb u t = u (prefixTime hb t) := rfl

theorem prefixRestrict_initial {b T : ℝ≥0} (hb : b ≤ T) (u : Trajectory T) :
    prefixRestrict hb u (initialTime b) = u (initialTime T) := rfl

theorem prefixRestrict_sub {b T : ℝ≥0} (hb : b ≤ T) (u v : Trajectory T) :
    prefixRestrict hb (u - v) = prefixRestrict hb u - prefixRestrict hb v := rfl

theorem prefixRestrict_zero {b T : ℝ≥0} (hb : b ≤ T) :
    prefixRestrict hb (0 : Trajectory T) = 0 := rfl

theorem norm_prefixRestrict_le {b T : ℝ≥0} (hb : b ≤ T) (u : Trajectory T) :
    ‖prefixRestrict hb u‖ ≤ ‖u‖ :=
  ((prefixRestrict hb u).norm_le (norm_nonneg u)).mpr
    (fun t => norm_trajectory_apply_le T u (prefixTime hb t))

theorem norm_sub_apply_le_prefix {b T : ℝ≥0} (hb : b ≤ T) (u v : Trajectory T)
    (t : TimeInterval T) (ht : (t : ℝ) ≤ (b : ℝ)) :
    ‖u t - v t‖ ≤ ‖prefixRestrict hb (u - v)‖ :=
  norm_trajectory_apply_le b (prefixRestrict hb (u - v)) ⟨t.val, t.property.1, ht⟩

theorem prefixRestrict_linearTrajectory (η : ℝ) {b T : ℝ≥0} (hb : b ≤ T) (f : L2) :
    prefixRestrict hb (linearTrajectory η T f) = linearTrajectory η b f := rfl

theorem prefixRestrict_duhamel (η : ℝ) {b T : ℝ≥0} (hb : b ≤ T) (u v : Trajectory T) :
    prefixRestrict hb (duhamel η T u v) =
      duhamel η b (prefixRestrict hb u) (prefixRestrict hb v) := by
  apply ContinuousMap.ext
  intro t
  simp only [prefixRestrict_apply, duhamel_apply, duhamelTrajectory_apply,
    duhamelValue_eq_originalIntegral]
  apply intervalIntegral.integral_congr_Ioo_of_le t.property.1
  intro s hs
  rw [duhamelOriginalIntegrand_of_mem η T u v (prefixTime hb t) s
    ⟨hs.1.le, (hs.2.le.trans t.property.2).trans hb⟩ hs.2,
    duhamelOriginalIntegrand_of_mem η b (prefixRestrict hb u) (prefixRestrict hb v) t s
      ⟨hs.1.le, hs.2.le.trans t.property.2⟩ hs.2]
  rfl

theorem prefixRestrict_mildMap (η : ℝ) {b T : ℝ≥0} (hb : b ≤ T) (f : L2)
    (u : Trajectory T) : prefixRestrict hb (mildMap η T f u) =
      mildMap η b f (prefixRestrict hb u) := by
  simp only [mildMap, prefixRestrict_sub, prefixRestrict_linearTrajectory, prefixRestrict_duhamel]

theorem prefixRestrict_eq_iff {b T : ℝ≥0} (hb : b ≤ T) (u v : Trajectory T) :
    prefixRestrict hb u = prefixRestrict hb v ↔
      ∀ t : TimeInterval T, (t : ℝ) ≤ (b : ℝ) → u t = v t :=
  ⟨fun h t ht => congrArg (fun w : Trajectory b => w ⟨t.val, t.property.1, ht⟩) h,
    fun h => ContinuousMap.ext (fun t => h (prefixTime hb t) t.property.2)⟩

theorem IsWeightedMildSolution.prefix (η : ℝ) {b T : ℝ≥0} (hb : b ≤ T) (f : L2)
    (u : Trajectory T) (hu : IsWeightedMildSolution η T f u) :
    IsWeightedMildSolution η b f (prefixRestrict hb u) :=
  (isWeightedMildSolution_iff η b f _).mpr
    ((prefixRestrict_mildMap η hb f u).symm.trans
      (congrArg (prefixRestrict hb) ((isWeightedMildSolution_iff η T f u).mp hu)))

theorem IsWeightedMildSolution.initial (η : ℝ) (T : ℝ≥0) (f : L2) (u : Trajectory T)
    (hu : IsWeightedMildSolution η T f u) : u (initialTime T) = f := by
  simpa only [mildMap_initial] using
    (congrArg (fun v : Trajectory T => v (initialTime T))
      ((isWeightedMildSolution_iff η T f u).mp hu)).symm

end KS
