import KS.Stability.Reverse.JointFlankActualTailWeights
import Mathlib.Analysis.Calculus.ContDiff.RCLike
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Coordinates are the normalized argument, its four frozen background jets,
the true sampled amplitude divided by k³, and the anti-diffusion parameter k⁻². -/
noncomputable def frozenWaveSlots (f : ℝ → ℝ) (X : Fin 7 → ℝ) : ℝ × ℝ × ℝ :=
  let v := X 0
  let f₁ := iteratedDeriv 1 f v
  let f₂ := iteratedDeriv 2 f v
  let f₃ := iteratedDeriv 3 f v
  let f₄ := iteratedDeriv 4 f v
  let A := f₁*X 2+f₂*(X 1)^2
  let D := f₁*X 4+4*f₂*X 1*X 3+3*f₂*(X 2)^2+6*f₃*(X 1)^2*X 2+f₄*(X 1)^4
  (f v,-(X 6*f v+2*A),(D+X 6*A-f v*X 5*X 1+f₁*(X 4+X 6*X 2))/2)

/-- The full normalized frozen coefficient triple has a common Lipschitz constant
on each bounded jet box, independent of the radius of the comparison core. -/
theorem reverse_joint_normalized_frozen_slots (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤:ℕ∞) f)
    (R : ℝ) : ∃ L : NNReal,LipschitzOnWith L (frozenWaveSlots f) (Metric.closedBall 0 R) := by
  have hc : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hj (j : ℕ) : ContDiff ℝ 1 (iteratedDeriv j f) := by
    have hf' : ContDiff ℝ (j+1 : ℕ) f := hf.of_le (by simp)
    refine contDiff_one_iff_deriv.2 ⟨hf'.differentiable_iteratedDeriv' j,?_⟩
    rw [←iteratedDeriv_succ]
    exact hf.continuous_iteratedDeriv _ (by simp)
  have ev (i : Fin 7) : ContDiff ℝ 1 (fun X : Fin 7 → ℝ => X i) := contDiff_apply ℝ (fun _ : Fin 7 => ℝ) i
  have fJ (j : ℕ) : ContDiff ℝ 1 (fun X : Fin 7 → ℝ => iteratedDeriv j f (X 0)) := (hj j).comp (ev 0)
  have f₀ : ContDiff ℝ 1 (fun X : Fin 7 → ℝ => f (X 0)) := hc.comp (ev 0)
  have cs : ContDiff ℝ 1 (frozenWaveSlots f) := by
    unfold frozenWaveSlots
    fun_prop (disch := assumption)
  exact cs.contDiffOn.exists_lipschitzOnWith (by decide) (convex_closedBall _ _) (isCompact_closedBall _ _)
end KS.Stability
