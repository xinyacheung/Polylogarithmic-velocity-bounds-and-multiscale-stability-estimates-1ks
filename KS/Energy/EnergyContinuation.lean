module

public import KS.Energy.EnergyEstimates
public import KS.MildSolutions.Pasting
import Mathlib.Tactic.Ring

/-! # One autonomous continuation step inside a fixed finite time horizon -/

@[expose] public section
noncomputable section
open scoped NNReal

namespace KS

def energyRadius (T : ℝ≥0) (f : L2) : ℝ≥0 :=
  ⟨Real.exp ((T : ℝ) / 4) * ‖f‖, mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)⟩

theorem norm_initial_le_energyRadius (T : ℝ≥0) (f : L2) :
    ‖f‖ ≤ (energyRadius T f : ℝ) :=
  le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp_iff.mpr (div_nonneg T.property (by norm_num)))

theorem norm_terminal_le_energyRadius (T a : ℝ≥0) (haT : a ≤ T) (f : L2)
    (u : Trajectory a) (hu : IsWeightedMildSolution 0 a f u) (hreal : RealTrajectory a u) :
    ‖u (terminalTime a)‖ ≤ (energyRadius T f : ℝ) := by
  have hrate : (1 / 4 - (0 : ℝ)) * (terminalTime a : ℝ) = (a : ℝ) / 4 := by
    change (1 / 4 - (0 : ℝ)) * (a : ℝ) = (a : ℝ) / 4
    ring
  calc
    ‖u (terminalTime a)‖ ≤ Real.exp ((a : ℝ) / 4) * ‖f‖ := by
      simpa only [hrate] using hu.norm_le_exp 0 a f u hreal (terminalTime a)
    _ ≤ (energyRadius T f : ℝ) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right haT (by norm_num)))
        (norm_nonneg _)

theorem real_prefixRestrict {b T : ℝ≥0} (hb : b ≤ T) (u : Trajectory T)
    (hu : RealTrajectory T u) : RealTrajectory b (prefixRestrict hb u) :=
  fun t => hu (prefixTime hb t)

theorem exists_mildExtension_upTo (T a d : ℝ≥0) (f : L2) (u : Trajectory a)
    (hu : IsWeightedMildSolution 0 a f u) (hreal : RealTrajectory a u)
    (hadT : a + d ≤ T) (hd : d ≤ localTime 0 (energyRadius T f)) :
    ∃ w : Trajectory (a + d), IsWeightedMildSolution 0 (a + d) f w ∧
      RealTrajectory (a + d) w ∧
      prefixRestrict (le_add_of_nonneg_right (zero_le : (0 : ℝ≥0) ≤ d)) w = u := by
  have haT : a ≤ T := (le_add_of_nonneg_right (zero_le : (0 : ℝ≥0) ≤ d)).trans hadT
  let g : InitialBall (energyRadius T f) :=
    ⟨u (terminalTime a), by
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        norm_terminal_le_energyRadius T a haT f u hu hreal⟩
  let zFull := localSolution 0 (energyRadius T f) g
  let z := prefixRestrict hd zFull
  have hz : IsWeightedMildSolution 0 d (u (terminalTime a)) z :=
    (localSolution_isWeightedMildSolution 0 (energyRadius T f) g).prefix 0 hd g.val zFull
  have hzreal : RealTrajectory d z :=
    real_prefixRestrict hd zFull (real_localSolution 0 (energyRadius T f) g (hreal (terminalTime a)))
  have hmatch := hz.initial 0 d _ z
  exact ⟨pasteTrajectory a d u z hmatch, pasteTrajectory_isWeightedMildSolution a d f u z hu hz,
    real_pasteTrajectory a d u z hmatch hreal hzreal, pasteTrajectory_prefix a d u z hmatch⟩

end KS
