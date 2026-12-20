import KS.Stability.Reverse.JointNormalizedFrozenSlots
import KS.Stability.Flanks.FlankCompositionJets
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- On an exact stationary wave in its own moving coordinate, all material entries
in the normalized frozen data give precisely the true fourth-order static form. -/
theorem reverse_joint_traveling_wave_slots (f Φ : ℝ → ℝ) (cf : ContDiff ℝ 4 f) (cΦ : ContDiff ℝ 4 Φ)
    (ε z : ℝ) (wave : iteratedDeriv 4 Φ z+ε*iteratedDeriv 2 Φ z+Φ z*deriv Φ z=0) :
    let w := fun y => f (Φ y)
    let X : Fin 7 → ℝ := ![Φ z,deriv Φ z,iteratedDeriv 2 Φ z,iteratedDeriv 3 Φ z,iteratedDeriv 4 Φ z,1,ε]
    frozenWaveSlots f X=(w z,-(ε*w z+2*iteratedDeriv 2 w z),
      (iteratedDeriv 4 w z+ε*iteratedDeriv 2 w z-deriv (w*Φ) z)/2) := by
  intro w X
  obtain ⟨d₂,d₄⟩ := real_composition_second_fourth f Φ cf cΦ z
  have dw : HasDerivAt w (deriv f (Φ z)*deriv Φ z) z :=
    (((cf.differentiable (by decide)) _).hasDerivAt).comp z (((cΦ.differentiable (by decide)) _).hasDerivAt)
  have dp := (dw.mul (((cΦ.differentiable (by decide)) z).hasDerivAt)).deriv
  dsimp only [w] at *
  simp only [iteratedDeriv_one] at d₂ d₄
  simp [frozenWaveSlots,X,Matrix.cons_val_zero,iteratedDeriv_one,d₂,d₄,dp]
  linear_combination (deriv f (Φ z))*wave
end KS.Stability
