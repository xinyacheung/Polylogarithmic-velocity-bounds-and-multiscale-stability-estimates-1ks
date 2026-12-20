module

public import KS.Energy.H2EnergyPairing
public import KS.Regularity.MildTimeDerivative
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The actual time derivative of the original trajectory's squared L² norm -/

@[expose] public section
noncomputable section
open scoped NNReal InnerProductSpace

namespace KS

theorem hasDerivAt_l2_norm_sq {v : ℝ → L2} {v' : L2} {t : ℝ} (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => ‖v s‖ ^ 2) (2 * (⟪v t, v'⟫_ℂ).re) t := by
  have h := (RCLike.reCLM : ℂ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (hv.inner ℂ hv)
  change HasDerivAt (fun s => (⟪v s, v s⟫_ℂ).re)
    (⟪v t, v'⟫_ℂ + ⟪v', v t⟫_ℂ).re t at h
  have hself : (fun s : ℝ => (⟪v s, v s⟫_ℂ).re) = fun s => ‖v s‖ ^ 2 :=
    funext fun s => inner_self_eq_norm_sq (𝕜 := ℂ) (v s)
  have hsymm : (⟪v', v t⟫_ℂ).re = (⟪v t, v'⟫_ℂ).re :=
    inner_re_symm (𝕜 := ℂ) v' (v t)
  rw [hself] at h
  exact h.congr_deriv (by rw [Complex.add_re, hsymm, two_mul])

def mildEnergy (T : ℝ≥0) (u : Trajectory T) (t : ℝ) : ℝ :=
  ‖trajectoryExtend T u t‖ ^ 2

theorem continuous_mildEnergy (T : ℝ≥0) (u : Trajectory T) : Continuous (mildEnergy T u) :=
  (continuous_trajectoryExtend T u).norm.pow 2

theorem IsWeightedMildSolution.hasDerivAt_mildEnergy_on_tail (η : ℝ) (b T : ℝ≥0)
    (hb : 0 < b) (hbT : b ≤ T) (f : L2) (u : Trajectory T)
    (hu : IsWeightedMildSolution η T f u) (hreal : RealTrajectory T u)
    (t : ℝ) (ht : t ∈ Set.Ioo (b : ℝ) (T : ℝ)) :
    let U := mildH2TrajectoryFrom η b T hb f u ⟨t, ht.1.le, ht.2.le⟩
    HasDerivAt (mildEnergy T u)
      (2 * (-η * mildEnergy T u t + ‖h2D1 U‖ ^ 2 - ‖h2D2 U‖ ^ 2)) t := by
  dsimp only
  let s : Set.Icc (b : ℝ) (T : ℝ) := ⟨t, ht.1.le, ht.2.le⟩
  let U := mildH2TrajectoryFrom η b T hb f u s
  let x := u (includeTimeIntervalFrom b T s)
  have hx : trajectoryExtend T u t = x :=
    trajectoryExtend_of_mem T u t ⟨b.property.trans ht.1.le, ht.2.le⟩
  have hU : h2ToL2 U = x := h2ToL2_mildH2TrajectoryFrom η b T hb f u hu s
  have hself : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  have hD2 : (⟪x, h2D2 U⟫_ℂ).re = -‖h2D1 U‖ ^ 2 := by
    rw [← hU]
    exact re_inner_h2ToL2_h2D2 U
  have hD4 : (⟪x, mildD4Trajectory η b T hb hbT f u s⟫_ℂ).re = ‖h2D2 U‖ ^ 2 :=
    re_inner_mildD4Trajectory η b T hb hbT f u hu s
  have hcancel :
      (⟪x, h2TailSquareData h2D1 (mildH2TrajectoryFrom η b T hb f u) s⟫_ℂ).re = 0 :=
    re_inner_mildH2TrajectoryFrom_square_eq_zero η b T hb f u hu hreal s
  have h := hasDerivAt_l2_norm_sq (hu.hasDerivAt_trajectoryExtend_on_tail_apply η b T hb hbT f u t ht)
  refine h.congr_deriv ?_
  change 2 * (⟪trajectoryExtend T u t, mildPDERHS η b T hb hbT f u s⟫_ℂ).re =
    2 * (-η * ‖trajectoryExtend T u t‖ ^ 2 + ‖h2D1 U‖ ^ 2 - ‖h2D2 U‖ ^ 2)
  rw [mildPDERHS_apply, mildForcing_apply, hx]
  change 2 * (⟪x, (-η) • x - h2D2 U - mildD4Trajectory η b T hb hbT f u s -
    Real.exp (η * t) • h2TailSquareData h2D1 (mildH2TrajectoryFrom η b T hb f u) s⟫_ℂ).re = _
  simp only [inner_sub_right, inner_smul_right_eq_smul, Complex.sub_re, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    hself, hD2, hD4, hcancel]
  ring

theorem IsWeightedMildSolution.hasDerivAt_mildEnergy_le (η : ℝ) (T : ℝ≥0)
    (f : L2) (u : Trajectory T) (hu : IsWeightedMildSolution η T f u) (hreal : RealTrajectory T u)
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) (T : ℝ)) :
    ∃ d : ℝ, HasDerivAt (mildEnergy T u) d t ∧ d ≤ 2 * (1 / 4 - η) * mildEnergy T u t := by
  let b : ℝ≥0 := ⟨t / 2, (half_pos ht.1).le⟩
  have hb : 0 < b := half_pos ht.1
  have hbt : (b : ℝ) < t := half_lt_self ht.1
  have hbT : b ≤ T := (hbt.trans ht.2).le
  let s : Set.Icc (b : ℝ) (T : ℝ) := ⟨t, hbt.le, ht.2.le⟩
  let U := mildH2TrajectoryFrom η b T hb f u s
  have hU : h2ToL2 U = trajectoryExtend T u t :=
    (h2ToL2_mildH2TrajectoryFrom η b T hb f u hu s).trans (trajectoryExtend_of_mem T u t
      ⟨ht.1.le, ht.2.le⟩).symm
  refine ⟨_, hu.hasDerivAt_mildEnergy_on_tail η b T hb hbT f u hreal t ⟨hbt, ht.2⟩, ?_⟩
  have hlinear := h2_linearEnergy_le U
  rw [hU] at hlinear
  change 2 * (-η * ‖trajectoryExtend T u t‖ ^ 2 + ‖h2D1 U‖ ^ 2 - ‖h2D2 U‖ ^ 2) ≤
    2 * (1 / 4 - η) * ‖trajectoryExtend T u t‖ ^ 2
  nlinarith only [hlinear]

end KS
