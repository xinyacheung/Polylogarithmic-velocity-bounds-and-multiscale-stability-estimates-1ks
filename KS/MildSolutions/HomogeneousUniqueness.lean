module

public import KS.Semigroup.LinearDistributionGraph
public import KS.Foundations.Trajectory
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import KS.Energy.MildEnergyDerivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Homogeneous uniqueness through the actual time primitive -/

@[expose] public section
noncomputable section
open MeasureTheory SchwartzMap
open scoped NNReal InnerProductSpace Topology

namespace KS

def trajectoryPrimitive (T : ℝ≥0) (w : Trajectory T) (r : ℝ) : L2 :=
  ∫ s : ℝ in 0..r, trajectoryExtend T w s

theorem intervalIntegrable_trajectoryExtend (T : ℝ≥0) (w : Trajectory T) (a b : ℝ) :
    IntervalIntegrable (trajectoryExtend T w) volume a b :=
  (continuous_trajectoryExtend T w).intervalIntegrable a b

theorem hasDerivAt_trajectoryPrimitive (T : ℝ≥0) (w : Trajectory T) (r : ℝ) :
    HasDerivAt (trajectoryPrimitive T w) (trajectoryExtend T w r) r :=
  intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_trajectoryExtend T w 0 r)
    ((continuous_trajectoryExtend T w).stronglyMeasurableAtFilter volume (𝓝 r))
    (continuous_trajectoryExtend T w).continuousAt

theorem continuous_trajectoryPrimitive (T : ℝ≥0) (w : Trajectory T) :
    Continuous (trajectoryPrimitive T w) :=
  continuous_iff_continuousAt.mpr fun r => (hasDerivAt_trajectoryPrimitive T w r).continuousAt

theorem trajectoryPrimitive_zero (T : ℝ≥0) (w : Trajectory T) : trajectoryPrimitive T w 0 = 0 :=
  intervalIntegral.integral_same

theorem distributionLinear_trajectoryPrimitive (T : ℝ≥0) (w : Trajectory T)
    (hH : ∀ (ψ : Schwartz) (t : TimeInterval T),
      schwartzTestL2 ψ (w t) =
        ∫ s : ℝ in 0..(t : ℝ), schwartzTestL2 (schwartzLinear 0 ψ) (trajectoryExtend T w s))
    (t : TimeInterval T) :
    distributionLinear (trajectoryPrimitive T w (t : ℝ) : 𝓢'(ℝ, ℂ)) = (w t : 𝓢'(ℝ, ℂ)) := by
  apply (distributionLinear_eq_iff_schwartzTest _ _).mpr
  intro ψ
  rw [hH ψ t, trajectoryPrimitive]
  exact (schwartzTestL2 (schwartzLinear 0 ψ)).intervalIntegral_comp_comm
    (intervalIntegrable_trajectoryExtend T w 0 t)

theorem trajectoryPrimitive_eq_zero_of_homogeneous (T : ℝ≥0) (w : Trajectory T)
    (hH : ∀ (ψ : Schwartz) (t : TimeInterval T),
      schwartzTestL2 ψ (w t) =
        ∫ s : ℝ in 0..(t : ℝ), schwartzTestL2 (schwartzLinear 0 ψ) (trajectoryExtend T w s))
    (t : TimeInterval T) : trajectoryPrimitive T w (t : ℝ) = 0 := by
  let Z := trajectoryPrimitive T w
  let E : ℝ → ℝ := fun r => Real.exp (-(1 / 2 : ℝ) * r) * ‖Z r‖ ^ 2
  have hE : Continuous E :=
    (continuous_const.mul continuous_id).rexp.mul ((continuous_trajectoryPrimitive T w).norm.pow 2)
  have hderiv (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) (T : ℝ)) :
      ∃ d : ℝ, HasDerivAt E d r ∧ d ≤ 0 := by
    let s : TimeInterval T := ⟨r, hr.1.le, hr.2.le⟩
    have hs : trajectoryExtend T w r = w s := trajectoryExtend_of_mem T w r s.property
    have hZ : HasDerivAt Z (w s) r := by
      rw [← hs]
      exact hasDerivAt_trajectoryPrimitive T w r
    have hgraph : distributionLinear (Z r : 𝓢'(ℝ, ℂ)) = (w s : 𝓢'(ℝ, ℂ)) :=
      distributionLinear_trajectoryPrimitive T w hH s
    have henergy := re_inner_le_of_distributionLinear (Z r) (w s) hgraph
    have hnorm := hasDerivAt_l2_norm_sq hZ
    have hweight := (hasDerivAt_const_mul (x := r) (-(1 / 2 : ℝ))).exp
    refine ⟨Real.exp (-(1 / 2 : ℝ) * r) *
      (2 * (⟪Z r, w s⟫_ℂ).re - (1 / 2 : ℝ) * ‖Z r‖ ^ 2), ?_, ?_⟩
    · exact (hweight.mul hnorm).congr_deriv (by ring)
    · exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith only [henergy])
  have hanti : AntitoneOn E (Set.Icc (0 : ℝ) (T : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) (T : ℝ)) hE.continuousOn ?_ ?_
    · rw [interior_Icc]
      intro r hr
      obtain ⟨_, hd, _⟩ := hderiv r hr
      exact hd.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro r hr
      obtain ⟨d, hd, hle⟩ := hderiv r hr
      rw [hd.deriv]
      exact hle
  have hE₀ : E 0 = 0 := by simp [E, Z, trajectoryPrimitive_zero]
  have hnonpos : E (t : ℝ) ≤ 0 := by
    rw [← hE₀]
    exact hanti ⟨le_rfl, T.property⟩ t.property t.property.1
  have hnorm : ‖Z (t : ℝ)‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hnonpos (Real.exp_pos _)
  exact norm_eq_zero.mp (by nlinarith only [hnorm, norm_nonneg (Z (t : ℝ))])

theorem trajectory_eq_zero_of_homogeneous (T : ℝ≥0) (w : Trajectory T)
    (hH : ∀ (ψ : Schwartz) (t : TimeInterval T),
      schwartzTestL2 ψ (w t) =
        ∫ s : ℝ in 0..(t : ℝ), schwartzTestL2 (schwartzLinear 0 ψ) (trajectoryExtend T w s)) :
    w = 0 := by
  apply ContinuousMap.ext
  intro t
  change w t = 0
  apply l2_eq_of_schwartzTestL2_eq
  intro ψ
  have htest := (distributionLinear_eq_iff_schwartzTest _ _).mp
    (distributionLinear_trajectoryPrimitive T w hH t) ψ
  simpa only [trajectoryPrimitive_eq_zero_of_homogeneous T w hH t, map_zero] using htest

end KS
