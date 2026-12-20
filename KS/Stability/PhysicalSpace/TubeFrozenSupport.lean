import KS.Stability.Estimates.FrozenTubeMixedSupport
import KS.Stability.PhysicalSpace.TubeTestFamily
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

/-- All six genuine frozen profiles, including the time differentiated
ones, retain mixed support on one inherited/artificial branch leaf. -/
theorem physical_tube_frozen_support
    (ψ : Fin 4 → C(ℝ,ℝ)) (hψ : ∀ i z,2 < |z| → ψ i z=0)
    (l d v e o u w t lc dc lm dm : ℝ) (hw : 0<w)
    (hd : 0<d+e*t) (hc : 0<dc)
    (hl : lc=lm ∨ l+v*t≤o+u*t-3*w)
    (hr : lc+dc=lm+dm ∨ o+u*t+3*w≤l+v*t+(d+e*t)) :
    let j := tubeCutJetFamily ψ l d v e o u w t
    let dj := tubeCutTimeJetFamily ψ l d v e o u w t
    ∀ z∈({j,dj} : Set (Fin 3 → C(ℝ,ℝ))),∀ i,
      MixedWallSupport lc dc lm dm (z i) := by
  intro j dj z hz i
  have zero (y : ℝ)
      (hp : ∀ k : Fin 4,ψ k ((l+v*t+(d+e*t)*y-(o+u*t))/w)=0) : z i y=0 := by
    rcases hz with h|h
    · subst z
      fin_cases i <;> simp [j,tubeCutJetFamily,hp]
    · have h' : z=dj := h
      subst z
      fin_cases i <;> simp [dj,tubeCutTimeJetFamily,hp]
  apply mixed_support_of_sides hc
  · refine hl.imp_right ?_
    intro h y hy
    apply zero
    intro k
    exact tube_profile_left_zero (l+v*t) (d+e*t) (o+u*t) w hd hw h (ψ k) (hψ k) y hy
  · refine hr.imp_right ?_
    intro h y hy
    apply zero
    intro k
    exact tube_profile_right_zero (l+v*t) (d+e*t) (o+u*t) w hd hw h (ψ k) (hψ k) y hy

end KS.Stability
