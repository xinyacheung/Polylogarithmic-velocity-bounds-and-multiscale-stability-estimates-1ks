import KS.Stability.PhysicalSpace.LinearizedHeightStep
import KS.Stability.PhysicalSpace.LinearizedHeightUniqueness

open MeasureTheory SchwartzMap LineDeriv
open scoped NNReal

namespace KS.Stability

/-- Recover both actual mild formulas from the weak integral equation, by
subtracting the matching inhomogeneous formula and using homogeneous uniqueness. -/
theorem IsPhysicalLinearizedHeight.mild (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) :
    let u := shiftedKSHeightSlope φ₀ hφ s T
    let z := heightSlopeTrajectory T P
    heightValueTrajectory T P =
      linearTrajectory 0 T (h1ToL2 P₀) - linearizedHeightDuhamel T u z ∧
    z = linearTrajectory 0 T (h1D1 P₀) - linearizedSlopeDuhamel T u z := by
  let u := shiftedKSHeightSlope φ₀ hφ s T
  let z := heightSlopeTrajectory T P
  let a := heightValueTrajectory T P
  let H := linearizedHeightDuhamel T u z
  let A := linearTrajectory 0 T (h1ToL2 P₀) - H
  let w := a - A
  have hw (ψ : Schwartz) (t : TimeInterval T) :
      schwartzTestL2 ψ (w t) =
        ∫ r : ℝ in 0..(t : ℝ), schwartzTestL2 (schwartzLinear 0 ψ) (trajectoryExtend T w r) := by
    let θ := schwartzLinear 0 ψ
    let q := fun r : ℝ => schwartzTestL1 ψ (productL1 (trajectoryExtend T u r)
      (trajectoryExtend T z r) + productL1 (trajectoryExtend T z r) (trajectoryExtend T u r))
    let Fa := linearizedHeightWeakRHS φ₀ hφ s T P ψ
    let FA := fun r => schwartzTestL2 θ (trajectoryExtend T A r) - q r
    have hFa : IntervalIntegrable Fa volume 0 (t : ℝ) :=
      (continuous_linearizedHeightWeakRHS φ₀ hφ s T P ψ).intervalIntegrable _ _
    have hu := continuous_trajectoryExtend T u
    have hz := continuous_trajectoryExtend T z
    have hq : Continuous q := (schwartzTestL1 ψ).continuous.comp
      (((productL1.continuous.comp hu).clm_apply hz).add
        ((productL1.continuous.comp hz).clm_apply hu))
    have hFA : IntervalIntegrable FA volume 0 (t : ℝ) :=
      (((schwartzTestL2 θ).continuous.comp (continuous_trajectoryExtend T A)).sub hq).intervalIntegrable _ _
    have hA := schwartzTestL2_heightFormula_sub T (linearizedHeightSource T u z) H
      (fun r => (linearizedHeightDuhamel_eq_sourceIntegral T u z r).1)
      (fun r => (linearizedHeightDuhamel_eq_sourceIntegral T u z r).2)
      (h1ToL2 P₀) ψ t
    have hA' : schwartzTestL2 ψ (A t) - schwartzTestL2 ψ (h1ToL2 P₀) =
        ∫ r : ℝ in 0..(t : ℝ), FA r := by
      refine hA.trans (intervalIntegral.integral_congr fun r _ => ?_)
      rw [heightSourceExtend_linearizedHeightSource]
    have ha : schwartzTestL2 ψ (a t) - schwartzTestL2 ψ (h1ToL2 P₀) =
        ∫ r : ℝ in 0..(t : ℝ), Fa r := hP.2.2 ψ t
    calc
      _ = (schwartzTestL2 ψ (a t) - schwartzTestL2 ψ (h1ToL2 P₀)) -
          (schwartzTestL2 ψ (A t) - schwartzTestL2 ψ (h1ToL2 P₀)) := by
        change schwartzTestL2 ψ ((a - A) t) = _
        rw [ContinuousMap.sub_apply, map_sub]
        abel
      _ = ∫ r : ℝ in 0..(t : ℝ), Fa r - FA r := by
        rw [ha, hA', intervalIntegral.integral_sub hFa hFA]
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro r _
        change (schwartzTestL2 θ (trajectoryExtend T a r) - q r) -
          (schwartzTestL2 θ (trajectoryExtend T A r) - q r) = _
        simp only [w, trajectoryExtend, Function.comp_apply, ContinuousMap.sub_apply, map_sub]
        abel
  have h := trajectory_eq_zero_of_homogeneous T w hw
  change a - A = 0 at h
  have hval : a = A := sub_eq_zero.mp h
  refine ⟨hval, ContinuousMap.ext fun t => ?_⟩
  apply l2_toDistribution_injective
  let ι := Lp.toTemperedDistributionCLM ℂ (volume : Measure ℝ) 2
  let D := lineDerivOpCLM ℂ (𝓢'(ℝ, ℂ)) (1 : ℝ)
  have he : a t = A t := congrArg (fun v : Trajectory T => v t) hval
  have hδ : ι (z t) = D (ι (a t)) := h1D1_toDistribution (P t)
  change ι (z t) = ι (evolution 0 (timeNNReal t) (h1D1 P₀) -
    linearizedSlopeDuhamel T u z t)
  rw [hδ, he]
  change D (ι (evolution 0 (timeNNReal t) (h1ToL2 P₀) - H t)) = _
  rw [ι.map_sub, D.map_sub]
  exact ((congrArg₂ (· - ·)
    (distribution_derivative_evolution_h1 P₀ (timeNNReal t))
    (distribution_derivative_linearizedHeightDuhamel T u z t))).trans (ι.map_sub _ _).symm

theorem IsPhysicalLinearizedHeight.unique_on_admissible_step (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (P₀ : H1) (P Q : C(TimeInterval T, H1))
    (hsmall : 2 * duhamelBound 0 T * ‖shiftedKSHeightSlope φ₀ hφ s T‖ ≤ 1 / 2)
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P)
    (hQ : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ Q) : P = Q := by
  obtain ⟨hvP, hzP⟩ := hP.mild φ₀ hφ s T P₀ P
  obtain ⟨hvQ, hzQ⟩ := hQ.mild φ₀ hφ s T P₀ Q
  exact linearizedHeight_mild_unique T _ P₀ P Q hsmall _ _ hzP hzQ
    (fun t => congrArg (fun v : Trajectory T => v t) hvP)
    (fun t => congrArg (fun v : Trajectory T => v t) hvQ)


end KS.Stability
