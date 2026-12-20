import KS.Stability.PhysicalSpace.TubeCutJet
import KS.Stability.Estimates.SmoothSpaceTimeTest
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
noncomputable def tubeCutJetFamily (ψ : Fin 4 → C(ℝ,ℝ)) (l d v e o u w t : ℝ) : Fin 3 → C(ℝ,ℝ) :=
  let ξ : C(ℝ,ℝ) := ⟨fun y => (l+v*t+(d+e*t)*y-(o+u*t))/w,by fun_prop⟩
  let a := (d+e*t)/w
  ![(ψ 0).comp ξ,a • (ψ 1).comp ξ,a^2 • (ψ 2).comp ξ]
noncomputable def tubeCutTimeJetFamily (ψ : Fin 4 → C(ℝ,ℝ)) (l d v e o u w t : ℝ) : Fin 3 → C(ℝ,ℝ) :=
  let ξ : C(ℝ,ℝ) := ⟨fun y => (l+v*t+(d+e*t)*y-(o+u*t))/w,by fun_prop⟩
  let τ : C(ℝ,ℝ) := ⟨fun y => (v+e*y-u)/w,by fun_prop⟩
  let a := (d+e*t)/w
  ![τ*(ψ 1).comp ξ,(e/w) • (ψ 1).comp ξ+a • (τ*(ψ 2).comp ξ),
    (2*a*(e/w)) • (ψ 2).comp ξ+a^2 • (τ*(ψ 3).comp ξ)]
theorem physical_tube_time_jet (ψ : Fin 4 → C(ℝ,ℝ)) (hψ : ∀ i : Fin 3,∀ x,HasDerivAt (ψ i.castSucc) (ψ i.succ x) x)
    (l d v e o u w : ℝ) :
    let j := tubeCutJetFamily ψ l d v e o u w
    let h := tubeCutTimeJetFamily ψ l d v e o u w
    (∀ i,Continuous (fun z : ℝ × Icc (0:ℝ) 1 => h z.1 i z.2.val)) ∧
    ∀ t y i,HasDerivAt (fun r => j r i y) (h t i y) t := by
  intro j h
  constructor
  · intro i
    fin_cases i <;> dsimp [h,tubeCutTimeJetFamily] <;> fun_prop
  · intro t y i
    let a := fun r : ℝ => (d+e*r)/w
    let z := fun r : ℝ => (l+v*r+(d+e*r)*y-(o+u*r))/w
    let b := (v+e*y-u)/w
    have ha : HasDerivAt a (e/w) t := by
      simpa [a] using ((((hasDerivAt_id t).const_mul e).const_add d).div_const w)
    have hz : HasDerivAt z b t := by
      simpa [z,b] using ((((((hasDerivAt_id t).const_mul v).const_add l).add
        ((((hasDerivAt_id t).const_mul e).const_add d).mul_const y)).sub (((hasDerivAt_id t).const_mul u).const_add o)).div_const w)
    have hd (i : Fin 3) : HasDerivAt (fun r => ψ i.castSucc (z r)) (b*ψ i.succ (z t)) t := by
      simpa only [Function.comp_def,mul_comm] using (hψ i (z t)).comp t hz
    fin_cases i
    · exact hd 0
    · change HasDerivAt (fun r => a r*ψ 1 (z r)) ((e/w)*ψ 1 (z t)+a t*(b*ψ 2 (z t))) t
      exact ha.mul (hd 1)
    · change HasDerivAt (fun r => a r^2*ψ 2 (z r)) (2*a t*(e/w)*ψ 2 (z t)+a t^2*(b*ψ 3 (z t))) t
      have H : HasDerivAt (fun r => ψ 2 (z r)) (b*ψ 3 (z t)) t := hd 2
      have Hsq : HasDerivAt (fun r => a r^2) (2*a t*(e/w)) t := by
        have HH : HasDerivAt (fun r => a r*a r) ((e/w)*a t+a t*(e/w)) t := ha.mul ha
        rw [show 2*a t*(e/w)=(e/w)*a t+a t*(e/w) by ring]
        simpa only [pow_two] using HH
      exact Hsq.mul H
theorem physical_tube_frozen_jet (ψ : Fin 4 → C(ℝ,ℝ)) (hψ : ∀ i : Fin 3,∀ x,HasDerivAt (ψ i.castSucc) (ψ i.succ x) x)
    (l d v e o u w t : ℝ) :
    let j := tubeCutJetFamily ψ l d v e o u w t
    let h := tubeCutTimeJetFamily ψ l d v e o u w t
    ∀ g∈({j,h} : Set (Fin 3 → C(ℝ,ℝ))),(∀ y,HasDerivAt (g 0) (g 1 y) y) ∧ (∀ y,HasDerivAt (g 1) (g 2 y) y) := by
  intro j h g hg
  let a := (d+e*t)/w
  let z := fun y : ℝ => (l+v*t+(d+e*t)*y-(o+u*t))/w
  let b := fun y : ℝ => (v+e*y-u)/w
  have hb (y : ℝ) : HasDerivAt b (e/w) y := by
    simpa [b] using (((((hasDerivAt_id y).const_mul e).const_add v).sub_const u).div_const w)
  have hz (y : ℝ) : HasDerivAt z a y := by
    simpa [z,a] using (((((hasDerivAt_id y).const_mul (d+e*t)).const_add (l+v*t)).sub_const (o+u*t)).div_const w)
  have hd (i : Fin 3) (y : ℝ) : HasDerivAt (fun x => ψ i.castSucc (z x)) (a*ψ i.succ (z y)) y := by
    simpa only [Function.comp_def,mul_comm] using (hψ i (z y)).comp y (hz y)
  have h1 (y : ℝ) : HasDerivAt (fun x => ψ 1 (z x)) (a*ψ 2 (z y)) y := hd 1 y
  have h2 (y : ℝ) : HasDerivAt (fun x => ψ 2 (z x)) (a*ψ 3 (z y)) y := hd 2 y
  rcases hg with hgj | hgh
  · subst g
    refine ⟨hd 0,?_⟩
    intro y
    change HasDerivAt (fun x => a*ψ 1 (z x)) (a^2*ψ 2 (z y)) y
    convert (h1 y).const_mul a using 1; ring
  · have eq : g=h := hgh
    subst g
    constructor <;> intro y
    · change HasDerivAt (fun x => b x*ψ 1 (z x)) ((e/w)*ψ 1 (z y)+a*(b y*ψ 2 (z y))) y
      convert (hb y).mul (h1 y) using 1; ring
    · change HasDerivAt (fun x => (e/w)*ψ 1 (z x)+a*(b x*ψ 2 (z x))) (2*a*(e/w)*ψ 2 (z y)+a^2*(b y*ψ 3 (z y))) y
      convert ((h1 y).const_mul (e/w)).add (((hb y).mul (h2 y)).const_mul a) using 1; ring
end KS.Stability
