import KS.Stability.Estimates.MovingObservationChain
import KS.Stability.PhysicalSpace.LinearizedHeightRegularizedWindowL2
import KS.Stability.PhysicalSpace.LinearizedHeightConvolutionDrift

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology

namespace KS.Stability

/-- The actual weak linearized equation is covariant under observation
along an affine Galilean line. The extra derivative has the transport
sign +p; the material drift in the moving frame is therefore U-p. -/
theorem IsPhysicalLinearizedHeight.hasDerivAt_moving_regularized_value
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T,H1))
    (hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P) (ρ : Schwartz)
    (hcρ : HasCompactSupport (ρ : ℝ → ℂ)) (p s₀ x t : ℝ)
    (ht : t ∈ Ioo (s : ℝ) ((s : ℝ)+(T : ℝ))) :
    let V := linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ)
    let y := x+p*(t-s₀)
    HasDerivAt (fun τ => V τ (x+p*(τ-s₀)))
      ((linearizedHeightWeakRHS φ hφ s T P (centeredLinearizedHeightKernel ρ y) (t-s)).re+
        p*deriv (V t) y) t := by
  dsimp only
  let V := linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ)
  let y := x+p*(t-s₀)
  let a := fun τ => projIcc 0 (T : ℝ) T.property (τ-(s : ℝ))
  have ha (τ : ℝ) (hτ : τ ∈ Ioo (s : ℝ) ((s : ℝ)+(T : ℝ))) : (s : ℝ)+(a τ : ℝ)=τ := by
    have H : τ-(s : ℝ) ∈ Icc 0 (T : ℝ) := ⟨by linarith only [hτ.1],by linarith only [hτ.2]⟩
    have E := congrArg Subtype.val (Set.projIcc_of_mem (a := (0 : ℝ)) (b := (T : ℝ)) T.property H)
    change (a τ : ℝ) = τ-(s : ℝ) at E
    linarith only [E]
  have hc := hP.regularized_jet_joint_continuous φ hφ s T P₀ P ρ hcρ 1
  change Continuous (fun z : ℝ × ℝ => iteratedDeriv 1 (V ((s : ℝ)+(a z.1 : ℝ))) z.2) at hc
  simp only [iteratedDeriv_one] at hc
  have hQ : ContinuousAt (fun z : ℝ × ℝ => deriv (V z.1) z.2) (t,y) := by
    apply hc.continuousAt.congr
    have hN : Ioo (s : ℝ) ((s : ℝ)+(T : ℝ)) ×ˢ (univ : Set ℝ) ∈ 𝓝 (t,y) :=
      prod_mem_nhds (Ioo_mem_nhds ht.1 ht.2) univ_mem
    filter_upwards [hN] with z hz
    rw [ha z.1 hz.1]
  have hD (τ : ℝ) (hτ : τ ∈ Ioo (s : ℝ) ((s : ℝ)+(T : ℝ))) (w : ℝ) :
      HasDerivAt (V τ) (deriv (V τ) w) w := by
    have H := hP.regularizedValue_contDiff_four φ hφ s T P₀ P ρ hcρ (a τ)
    change ContDiff ℝ 4 (V ((s : ℝ)+(a τ : ℝ))) at H
    rw [ha τ hτ] at H
    exact (H.differentiable (by norm_num) w).hasDerivAt
  have H := hasDerivAt_straight_moving_observation (x := y) (p := p) ht
    (hasDerivAt_linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ) t y) hD hQ
  convert H using 1
  funext τ
  congr 1
  dsimp only [y]
  ring


end KS.Stability
