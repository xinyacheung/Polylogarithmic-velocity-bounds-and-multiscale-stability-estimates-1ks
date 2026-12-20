import KS.Stability.Localization.InteractionActual
import KS.Stability.Localization.InteractionReduced
open Set MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- The non-leading interaction source of the true equation involves
at most second jets. Both true time faces and the finite-boundary
spatial current are retained. -/
theorem local_interaction_actual_reduced (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p epoch x₀ r L t : ℝ} (lp : 0<L) (ht : 0<epoch+r^4*(L*t)) (x ℓ : ℝ)
    (ψ ψ' : ℝ→ℝ) (ψ'' : ℝ) (hψ : HasDerivAt ψ (ψ' x) x) (hψ' : HasDerivAt ψ' ψ'' x) :
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    let F := finiteProtectedHLSlowHeight φ hφ p epoch x₀ r L
    let ν := (L^3)⁻¹
    let η := r^2/L
    let E := fun t x => (U t x)^2/2
    let g := localKSEntropyFlux U ν η
    let δ := localIncrement ℓ
    let u := fun i y => iteratedDeriv i (U t) y
    let v := fun i y => u i (y+ℓ)
    let G := fun y => -(ψ y*δ F t y*δ g t y)+localInteractionCorrection ν ψ ψ' (δ F t) u v y
    let R := localInteractionRemainder ν η (ψ x) (ψ' x) ψ'' (δ F t x) (fun i => u i x) (fun i => v i x)
    HasDerivAt (fun z => ψ x*δ F z x*δ E z x) (deriv G x+ψ x*(δ U t x)^4/12+R) t ∧
    DifferentiableAt ℝ G x := by
  intro U F ν η E g δ u v G R
  let f := localKSFlux U ν η
  let D := localKSEntropySource U ν η
  let gx := fun t x => deriv (g t) x
  let T := ψ x*((-δ f t x)*δ E t x+δ F t x*(-δ gx t x+δ D t x))
  let X := -(ψ' x*δ F t x*δ g t x+ψ x*δ U t x*δ g t x+ψ x*δ F t x*δ gx t x)
  let B := ψ x*(δ U t x*δ g t x-δ f t x*δ E t x+δ F t x*δ D t x)+ψ' x*δ F t x*δ g t x
  have P := local_interaction_actual φ hφ (p:=p) (x₀:=x₀) lp ht x ℓ ψ (ψ' x) hψ
  change _ ∧ HasDerivAt (fun z => ψ x*δ F z x*δ E z x) T t ∧
    HasDerivAt (fun y => -(ψ y*δ F t y*δ g t y)) X x ∧ _ at P
  have law : T=X+B := by dsimp only [B]; linarith only [P.2.2.2]
  have H := finiteProtectedHLSlowVelocity_space_smooth φ hφ (p:=p) (x₀:=x₀) ht
  change ContDiff ℝ 4 (U t) at H
  have hj (i : ℕ) (hi : i<3) (y : ℝ) : HasDerivAt (u i) (u (i+1) y) y := by
    simpa only [u,iteratedDeriv_succ] using (H.differentiable_iteratedDeriv i (by exact_mod_cast (show i<4 by omega)) y).hasDerivAt
  have shift := (hasDerivAt_id x).add_const ℓ
  have hv (i : ℕ) (hi : i<3) : HasDerivAt (v i) (v (i+1) x) x := by
    convert ((hj i hi (x+ℓ)).comp x shift) using 1 <;> try rfl
    dsimp [v]; ring
  have Fx (y : ℝ) : HasDerivAt (F t) (U t y) y := hasDerivAt_finiteProtectedHLSlowHeight_space φ hφ lp ht y
  have hA : HasDerivAt (δ F t) (v 0 x-u 0 x) x := by
    convert (((Fx (x+ℓ)).comp x shift).sub (Fx x)) using 1 <;> try rfl
    simp only [u,v,iteratedDeriv_zero,mul_one]
  have C := local_interaction_reduce ν η x ψ ψ' (δ F t) ψ'' u v hψ hψ' hA (fun i hi => hj i hi x) hv
  have C' : HasDerivAt (localInteractionCorrection ν ψ ψ' (δ F t) u v) (B-ψ x*(δ U t x)^4/12-R) x := by
    simpa only [R,B,δ,localIncrement,E,f,g,D,localKSFlux,localKSEntropyFlux,localKSEntropySource,
      u,v,iteratedDeriv_zero,iteratedDeriv_one] using C
  have current := P.2.2.1.add C'
  change HasDerivAt G (X+(B-ψ x*(δ U t x)^4/12-R)) x at current
  refine ⟨?_,current.differentiableAt⟩
  apply P.2.1.congr_deriv
  rw [current.deriv]; linarith only [law]
end KS.Stability