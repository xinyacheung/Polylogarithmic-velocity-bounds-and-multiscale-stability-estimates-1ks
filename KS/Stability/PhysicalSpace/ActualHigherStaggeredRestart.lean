import KS.Stability.Estimates.NaturalMildSecondDerivativeAmplitude
import KS.Stability.Estimates.PositiveMildSquareLift

open MeasureTheory Set SchwartzMap LineDeriv
open scoped NNReal

namespace KS.Stability

/-- The order-two lift on the actual W34 strip has its own H² restart.
The source is the second derivative of the original quadratic term. -/
theorem actual_second_lift_natural_restart (a T : ℝ≥0)
    (ha : 0 < a) (haT : a ≤ T) (f : L2) (u : Trajectory T)
    (hu : IsWeightedMildSolution 0 T f u) (t : Icc (a : ℝ) (T : ℝ)) :
    let U := mildH2TrajectoryFrom 0 a T ha f u
    let V := mildD2H2Trajectory 0 a T ha haT f u
    V t = evolutionH2 0 (h2TailElapsed t) (V (h2TailStartTime haT)) -
      h2TailIntegral 0 haT (h2TailSquareData h2D2 U) t := by
  dsimp only
  apply h2ToL2_injective
  rw [map_sub,h2ToL2_evolutionH2,
    h2ToL2_mildD2H2Trajectory 0 a T ha haT f u hu,
    h2ToL2_mildD2H2Trajectory 0 a T ha haT f u hu]
  exact h2D2_mildH2TrajectoryFrom_restart 0 a T ha haT f u hu t

/-- The third derivative is a staggered restart with only two derivatives
on the linear time kernel of the nonlinear term. -/
theorem actual_third_derivative_staggered_restart (a T : ℝ≥0)
    (ha : 0 < a) (haT : a ≤ T) (f : L2) (u : Trajectory T)
    (hu : IsWeightedMildSolution 0 T f u)
    (t : Icc (a : ℝ) (T : ℝ)) (ht : 0 < h2TailElapsed t) :
    let U := mildH2TrajectoryFrom 0 a T ha f u
    let V := mildD2H2Trajectory 0 a T ha haT f u
    h2D1 (V t) = evolutionD1 0 (h2TailElapsed t) ht (h2ToL2 (V (h2TailStartTime haT))) -
      ∫ s in (a : ℝ)..(t : ℝ), tailDerivativeIntegrand 0
        (fun r => evolutionD2 0 r.val r.property) haT (h2TailSquareData h2D2 U) (t : ℝ) s := by
  dsimp only
  have H := congrArg (fun w : H2 => h2D1 w) (actual_second_lift_natural_restart a T ha haT f u hu t)
  rw [map_sub,h2D1_evolutionH2,← evolutionD1_h2ToL2 0 (h2TailElapsed t) ht,
    h2D1_h2TailIntegral] at H
  exact H

/-- The fourth derivative uses the continuous lift of the second
derivative of the actual square, with one derivative moved onto it. -/
theorem actual_fourth_derivative_staggered_restart (a T : ℝ≥0)
    (ha : 0 < a) (haT : a ≤ T) (f : L2) (u : Trajectory T)
    (hu : IsWeightedMildSolution 0 T f u) :
    let V := mildD2H2Trajectory 0 a T ha haT f u
    ∃ G : C(Icc (a : ℝ) (T : ℝ),H2),
      (∀ s, h2ToL2 (G s) = h2TailSquareData h2D2 (mildH2TrajectoryFrom 0 a T ha f u) s) ∧
      ∀ (t : Icc (a : ℝ) (T : ℝ)) (ht : 0 < h2TailElapsed t),
        h2D2 (V t) = evolutionD1 0 (h2TailElapsed t) ht (h2D1 (V (h2TailStartTime haT))) -
          ∫ s in (a : ℝ)..(t : ℝ), tailDerivativeIntegrand 0
            (fun r => evolutionD2 0 r.val r.property) haT
              ⟨fun s => h2D1 (G s), h2D1.continuous.comp G.continuous⟩ (t : ℝ) s := by
  dsimp only
  let V := mildD2H2Trajectory 0 a T ha haT f u
  let a₀ := h2TailStartTime haT
  obtain ⟨G,hG⟩ := exists_mildSquareSecondH2Trajectory 0 a T ha haT f u hu
  refine ⟨G,hG,?_⟩
  intro t ht
  have H := congrArg (fun w : H2 => h2D2 w) (actual_second_lift_natural_restart a T ha haT f u hu t)
  rw [map_sub,h2D2_evolutionH2,h2D2_h2TailIntegral] at H
  have hLinear :
      evolution 0 (h2TailElapsed t) (h2D2 (V a₀)) =
        evolutionD1 0 (h2TailElapsed t) ht (h2D1 (V a₀)) := by
    apply fourierL2.injective
    apply Lp.ext
    filter_upwards [coeFn_fourierL2_evolution 0 (h2TailElapsed t) (h2D2 (V a₀)),
      coeFn_fourierL2_evolutionD1 0 (h2TailElapsed t) ht (h2D1 (V a₀)),
      coeFn_fourierL2_h2D2_from_D1 (V a₀)] with ω h₁ h₂ h₃
    simp only [h₁,h₂,h₃,derivativeFrequencyMultiplier,
      Complex.ofReal_mul,Complex.ofReal_ofNat]
    ring
  rw [hLinear] at H
  rw [H]
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le t.property.1
  intro s hs
  have hsTail : s ∈ Icc (a : ℝ) (T : ℝ) := ⟨hs.1.le,hs.2.le.trans t.property.2⟩
  rw [tailDerivativeIntegrand_of_mem 0 _ haT _ _ s hsTail hs.2,
    tailDerivativeIntegrand_of_mem 0 _ haT _ _ s hsTail hs.2]
  congr 1
  rw [← hG]
  exact (natural_evolution_shift_D2_D3 _ _ _ _).2


end KS.Stability
