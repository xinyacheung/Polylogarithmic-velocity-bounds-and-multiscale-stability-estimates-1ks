import KS.Stability.FiniteIntervals.HLBulkFluxBalance
open Set
namespace KS.Stability
/-- Two-point interaction current. Both translates lie in the same actual
solution patch. Boundary cutoff current and the true entropy source remain
visible before estimating any terms. -/
theorem local_interaction_current
    (A E G : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) (t x a f g s ψ' : ℝ)
    (htA : HasDerivAt (fun z => A z x) (-f) t)
    (hxA : HasDerivAt (A t) a x)
    (htE : HasDerivAt (fun z => E z x) (-g+s) t)
    (hxG : HasDerivAt (G t) g x)
    (hψ : HasDerivAt ψ ψ' x) :
    let T := ψ x*((-f)*E t x + A t x*(-g+s))
    let X := -(ψ' *A t x*G t x+ψ x*a*G t x+ψ x*A t x*g)
    HasDerivAt (fun z => ψ x*A z x*E z x) T t ∧
    HasDerivAt (fun y => -(ψ y*A t y*G t y)) X x ∧
    T=X+ψ x*(a*G t x-f*E t x+A t x*s)+ψ' *A t x*G t x := by
  intro T X
  refine ⟨?_,?_,?_⟩
  · convert ((htA.const_mul (ψ x)).mul htE) using 1
    dsimp [T]; ring
  · convert (((hψ.mul hxA).mul hxG).neg) using 1
    dsimp [X]; ring
  · dsimp [T,X]; ring
/-- Inviscid terms from the mass and square-energy conservation laws have
the positive fourth-difference sign in the actual interaction current. -/
theorem local_interaction_quartic (u v : ℝ) :
    (v-u)*(v^3/3-u^3/3)-(v^2/2-u^2/2)^2=(v-u)^4/12 := by ring
end KS.Stability
