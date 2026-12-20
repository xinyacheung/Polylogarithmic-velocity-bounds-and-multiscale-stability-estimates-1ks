import KS.Stability.Localization.InteractionTrueJets
open Set MeasureTheory SchwartzMap
namespace KS.Stability
/-- Fixed physical-solution increment. Translation does not change temporal
coordinates; the two endpoints may move neither independently nor in time. -/
noncomputable def localIncrement (ℓ : ℝ) (u : ℝ→ℝ→ℝ) (t x : ℝ) : ℝ := u t (x+ℓ)-u t x
theorem local_interaction_actual (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p epoch x₀ r L t : ℝ} (lp : 0<L) (ht : 0<epoch+r^4*(L*t)) (x ℓ : ℝ)
    (ψ : ℝ→ℝ) (ψ' : ℝ) (hψ : HasDerivAt ψ ψ' x) :
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    let F := finiteProtectedHLSlowHeight φ hφ p epoch x₀ r L
    let ν := (L^3)⁻¹
    let η := r^2/L
    let E := fun t x => (U t x)^2/2
    let f := localKSFlux U ν η
    let g := localKSEntropyFlux U ν η
    let D := localKSEntropySource U ν η
    let δ := localIncrement ℓ
    let gx := fun t x => deriv (g t) x
    let T := ψ x*((-δ f t x)*δ E t x+δ F t x*(-δ gx t x+δ D t x))
    let X := -(ψ' *δ F t x*δ g t x+ψ x*δ U t x*δ g t x+ψ x*δ F t x*δ gx t x)
    δ F t x=(∫ y in x..x+ℓ,U t y) ∧
    HasDerivAt (fun z => ψ x*δ F z x*δ E z x) T t ∧
    HasDerivAt (fun y => -(ψ y*δ F t y*δ g t y)) X x ∧
    T=X+ψ x*(δ U t x*δ g t x-δ f t x*δ E t x+δ F t x*δ D t x)+ψ' *δ F t x*δ g t x := by
  intro U F ν η E f g D δ gx T X
  have P (y : ℝ) := local_interaction_true_jets φ hφ (p:=p) (x₀:=x₀) lp ht y
  have Ft (y : ℝ) : HasDerivAt (fun z => F z y) (-f t y) t := (P y).1
  have Fx (y : ℝ) : HasDerivAt (F t) (U t y) y := (P y).2.1
  have Et (y : ℝ) : HasDerivAt (fun z => E z y) (-(gx t y)+D t y) t := (P y).2.2.1
  have Gx (y : ℝ) : HasDerivAt (g t) (gx t y) y := (P y).2.2.2.hasDerivAt
  have shift := (hasDerivAt_id x).add_const ℓ
  have Aₜ : HasDerivAt (fun z => δ F z x) (-δ f t x) t := by
    apply ((Ft (x+ℓ)).sub (Ft x)).congr_deriv; dsimp [δ,localIncrement]; ring
  have Aₓ : HasDerivAt (δ F t) (δ U t x) x := by
    convert (((Fx (x+ℓ)).comp x shift).sub (Fx x)) using 1 <;> try rfl
    dsimp [δ,localIncrement]; ring
  have Eₜ : HasDerivAt (fun z => δ E z x) (-δ gx t x+δ D t x) t := by
    apply ((Et (x+ℓ)).sub (Et x)).congr_deriv; dsimp [δ,localIncrement]; ring
  have Gₓ : HasDerivAt (δ g t) (δ gx t x) x := by
    convert (((Gx (x+ℓ)).comp x shift).sub (Gx x)) using 1 <;> try rfl
    dsimp [δ,localIncrement]; ring
  have uc : Continuous (U t) := (finiteProtectedHLSlowVelocity_space_smooth φ hφ ht).continuous
  refine ⟨?_, local_interaction_current (δ F) (δ E) (δ g) ψ t x _ _ _ _ ψ' Aₜ Aₓ Eₜ Gₓ hψ⟩
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => Fx y) (uc.intervalIntegrable _ _)).symm
end KS.Stability