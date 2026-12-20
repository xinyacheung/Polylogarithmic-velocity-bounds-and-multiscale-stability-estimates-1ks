import KS.Stability.Estimates.MovingActualGeometricCoefficient
import Mathlib.Analysis.Calculus.FDeriv.Measurable

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators

namespace KS.Stability

set_option maxHeartbeats 600000 in
/-- The actual observation has one time derivative bound on the whole
receiving plane. This bound is for integrability in a fixed window,
not a replacement for the signed physical ancestor material law. -/
theorem PhysicalFiniteHeightLayer.observe_time_deriv_info {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) (p s₀ : ℝ) :
    let D := fun z : ℝ × ℝ => deriv (j.observe p s₀ z.2) z.1
    Measurable D ∧ ∀ z, |D z| ≤ |j.θ/2| *
      (2*(j.K : ℝ)+2*(j.L : ℝ)*|p-j.speed|) := by
  dsimp only
  constructor
  · have hC : Continuous (Function.uncurry (j.observe p s₀)) := by
      exact ((j.observe_joint_continuous p s₀).comp continuous_swap).congr
        (by rintro ⟨x,t⟩; rfl)
    have H : Measurable (fun z : ℝ × ℝ => deriv (j.observe p s₀ z.1) z.2) :=
      measurable_deriv_with_param (f := j.observe p s₀) hC
    have HS : Measurable ((fun z : ℝ × ℝ => deriv (j.observe p s₀ z.1) z.2) ∘ Prod.swap) :=
      H.comp measurable_swap
    change Measurable (fun z : ℝ × ℝ => deriv (j.observe p s₀ z.2) z.1) at HS
    exact HS
  · intro z
    let H := physicalKSGalileanHeight φ hφ j.speed j.epoch
    let f := finiteClippedEnvelopeGap H j.hab j.huv j.age
    let y := fun t => z.2+p*(t-s₀)-j.speed*(t-j.epoch)
    let K : NNReal := ⟨|j.θ/2| * (2*(j.K : ℝ)+2*(j.L : ℝ)*|p-j.speed|),by positivity⟩
    have H₀ : LipschitzWith K (j.observe p s₀ z.2) := by
      apply LipschitzWith.of_dist_le_mul
      intro t r
      have hX := finiteClippedEnvelopeGap_space_lipschitz H j.hab j.huv j.hAge j.L.coe_nonneg
        j.spaceLip t (y t) (y r)
      have hT := (finiteClippedEnvelopeGap_time_lipschitz (x := y r) H j.hab j.huv
        j.hAge j.timeLip j.spaceLip).dist_le_mul t r
      rw [Real.dist_eq,Real.dist_eq,NNReal.coe_add] at hT
      change |f (t,y r)-f (r,y r)| ≤ _ at hT
      change |f (t,y t)-f (t,y r)| ≤ _ at hX
      have hY : |y t-y r|=|p-j.speed| * |t-r| := by
        rw [show y t-y r=(p-j.speed)*(t-r) by dsimp [y]; ring,abs_mul]
      rw [hY] at hX
      rw [Real.dist_eq,Real.dist_eq]
      change |j.θ/2*f (t,y t)-j.θ/2*f (r,y r)| ≤
        (|j.θ/2| * (2*(j.K : ℝ)+2*(j.L : ℝ)*|p-j.speed|))*|t-r|
      rw [←mul_sub,abs_mul]
      have hA := calc
        |f (t,y t)-f (r,y r)| =
            |(f (t,y t)-f (t,y r))+(f (t,y r)-f (r,y r))| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := add_le_add hX hT
      exact (mul_le_mul_of_nonneg_left hA (abs_nonneg _)).trans_eq (by ring)
    have h := norm_deriv_le_of_lipschitz (x₀ := z.1) H₀
    rw [Real.norm_eq_abs] at h
    change |deriv (j.observe p s₀ z.2) z.1| ≤ (K : ℝ)
    exact h


end KS.Stability
