import KS.Stability.Localization.InteractionActual
open Set SchwartzMap
namespace KS.Stability
noncomputable def localKSEntropyTime (U : ℝ→ℝ→ℝ) (ν η t x : ℝ) : ℝ :=
  U t x*(-ν*iteratedDeriv 4 (U t) x-η*iteratedDeriv 2 (U t) x-U t x*deriv (U t) x)
theorem local_interaction_time_current (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p epoch x₀ r L t : ℝ} (lp : 0<L) (ht : 0<epoch+r^4*(L*t)) (x ℓ ψ : ℝ) :
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    let F := finiteProtectedHLSlowHeight φ hφ p epoch x₀ r L
    let ν := (L^3)⁻¹
    let η := r^2/L
    let E := fun t x => (U t x)^2/2
    let f := localKSFlux U ν η
    let D := localKSEntropyTime U ν η
    let δ := localIncrement ℓ
    HasDerivAt (fun z => ψ*δ F z x*δ E z x) (ψ*((-δ f t x)*δ E t x+δ F t x*δ D t x)) t := by
  intro U F ν η E f D δ
  have Ft (x : ℝ) : HasDerivAt (fun z => F z x) (-f t x) t := (local_interaction_true_jets φ hφ lp ht x).1
  have Et (x : ℝ) : HasDerivAt (fun z => E z x) (D t x) t := by
    have d := hasDerivAt_finiteProtectedHLSlowVelocity_PDE φ hφ (p:=p) (x₀:=x₀) lp ht x
    convert ((d.pow 2).div_const 2) using 1
    dsimp only [D,localKSEntropyTime,ν,η,U]; ring
  have A := (Ft (x+ℓ)).sub (Ft x)
  have B := (Et (x+ℓ)).sub (Et x)
  convert (A.const_mul ψ).mul B using 1 <;> try rfl
  simp only [δ,localIncrement,Pi.sub_apply]; ring
end KS.Stability
