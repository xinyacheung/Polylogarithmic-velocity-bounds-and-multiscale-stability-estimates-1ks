import KS.Stability.Localization.InteractionCurrent
import KS.Stability.FiniteIntervals.HLJointSlowJet
open Set MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Actual mass flux, entropy flux and square-entropy source of one
physical KS solution in its receiving hyperbolic coordinates. -/
noncomputable def localKSFlux (U : ℝ → ℝ → ℝ) (ν η t x : ℝ) : ℝ :=
  (U t x)^2/2+ν*iteratedDeriv 3 (U t) x+η*deriv (U t) x
noncomputable def localKSEntropyFlux (U : ℝ → ℝ → ℝ) (ν η t x : ℝ) : ℝ :=
  (U t x)^3/3+ν*(U t x*iteratedDeriv 3 (U t) x-deriv (U t) x*iteratedDeriv 2 (U t) x)+η*U t x*deriv (U t) x
noncomputable def localKSEntropySource (U : ℝ → ℝ → ℝ) (ν η t x : ℝ) : ℝ :=
  -ν*(iteratedDeriv 2 (U t) x)^2+η*(deriv (U t) x)^2
theorem local_interaction_true_jets (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p epoch x₀ r L t : ℝ} (lp : 0<L) (ht : 0<epoch+r^4*(L*t)) (x : ℝ) :
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    let F := finiteProtectedHLSlowHeight φ hφ p epoch x₀ r L
    let ν := (L^3)⁻¹
    let η := r^2/L
    let E := fun t x => (U t x)^2/2
    let f := localKSFlux U ν η
    let g := localKSEntropyFlux U ν η
    let D := localKSEntropySource U ν η
    HasDerivAt (fun z => F z x) (-f t x) t ∧ HasDerivAt (F t) (U t x) x ∧
    HasDerivAt (fun z => E z x) (-(deriv (g t) x)+D t x) t ∧ DifferentiableAt ℝ (g t) x := by
  intro U F ν η E f g D
  have H := finiteProtectedHLSlowVelocity_space_smooth φ hφ (p:=p) (x₀:=x₀) ht
  change ContDiff ℝ 4 (U t) at H
  have hx (n : ℕ) (hn : n<4) : HasDerivAt (iteratedDeriv n (U t)) (iteratedDeriv (n+1) (U t) x) x := by
    simpa only [iteratedDeriv_succ] using (H.differentiable_iteratedDeriv n (by exact_mod_cast hn) x).hasDerivAt
  have u₀ := hx 0 (by decide)
  have u₁ := hx 1 (by decide)
  have u₂ := hx 2 (by decide)
  have u₃ := hx 3 (by decide)
  simp only [iteratedDeriv_zero] at u₀
  simp only [iteratedDeriv_one] at u₁
  have G := ((((u₀.pow 3).div_const 3).add (((u₀.mul u₃).sub (u₁.mul u₂)).const_mul ν)).add ((u₀.const_mul η).mul u₁))
  have dg : HasDerivAt (g t) ((U t x)^2*deriv (U t) x+ν*(U t x*iteratedDeriv 4 (U t) x-(iteratedDeriv 2 (U t) x)^2)+η*((deriv (U t) x)^2+U t x*iteratedDeriv 2 (U t) x)) x := by
    convert G using 1 <;> try rfl
    norm_num [iteratedDeriv_one]; ring
  refine ⟨?_,hasDerivAt_finiteProtectedHLSlowHeight_space φ hφ lp ht x,?_,dg.differentiableAt⟩
  · have Ht := hasDerivAt_finiteProtectedHLSlowHeight_time φ hφ (p:=p) (x₀:=x₀) lp ht x
    apply Ht.congr_deriv
    dsimp only [f,localKSFlux,U,ν,η]; ring
  · have Ht := hasDerivAt_finiteProtectedHLSlowVelocity_PDE φ hφ (p:=p) (x₀:=x₀) lp ht x
    rw [dg.deriv]
    convert ((Ht.pow 2).div_const 2) using 1
    dsimp only [U,D,localKSEntropySource,ν,η]; ring
end KS.Stability
