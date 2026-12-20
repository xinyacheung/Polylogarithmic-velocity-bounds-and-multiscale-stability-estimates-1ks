import KS.Stability.FiniteIntervals.HLPressureFlux
import KS.Stability.FiniteIntervals.ProtectedHLEntropySource
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Polynomial currents as continuous functions of the actual finite jets. -/
theorem finite_HL_pressure_flux_joint {u psix : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (m V D ν η eps temp : ℝ)
    (hu : ContinuousOn (fun z : ℝ × ℝ => u z.1 z.2) S)
    (h₁ : ContinuousOn (fun z : ℝ × ℝ => deriv (u z.1) z.2) S)
    (h₂ : ContinuousOn (fun z : ℝ × ℝ => iteratedDeriv 2 (u z.1) z.2) S)
    (h₃ : ContinuousOn (fun z : ℝ × ℝ => iteratedDeriv 3 (u z.1) z.2) S)
    (hf : ContinuousOn (fun z : ℝ × ℝ => psix z.1 z.2) S) :
    ContinuousOn (fun z : ℝ × ℝ => hLPressureFlux (u z.1) (psix z.1) z.2 m V D ν η eps temp) S ∧
    ContinuousOn (fun z : ℝ × ℝ => finiteProtectedHLEntropyFlux (u z.1 z.2) m-
      finiteProtectedHLEntropyStress (u z.1) ν η m z.2-m*V/2) S := by
  constructor
  · dsimp only [hLPressureFlux]
    fun_prop (disch := assumption)
  · dsimp only [finiteProtectedHLEntropyFlux,finiteProtectedHLEntropyStress]
    fun_prop (disch := assumption)
end KS.Stability
