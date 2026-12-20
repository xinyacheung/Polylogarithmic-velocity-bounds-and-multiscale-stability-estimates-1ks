import KS.Stability.FiniteIntervals.HLBulkFluxBalance
import KS.Stability.Localization.DissipationBulkPrice
open Set MeasureTheory
namespace KS.Stability
/-- Genuine finite-box KS energy balance with both time faces. The temporal
jet satisfies the actual nonlinear equation at the points in the box. -/
theorem local_mass_test_balance (J : ℕ → ℝ → ℝ → ℝ) (K : ℕ → ℝ → ℝ → ℝ) (Kt : ℝ → ℝ → ℝ)
    (ν η a b : ℝ) (ab : a≤b)
    (cK : ∀ i≤4,ContinuousOn (Function.uncurry (K i)) (Icc a b ×ˢ Icc (-1:ℝ) 1))
    (cKt : ContinuousOn (Function.uncurry Kt) (Icc a b ×ˢ Icc (-1:ℝ) 1))
    (kdx : ∀ i<4,∀ t∈Icc a b,∀ y∈Icc (-1:ℝ) 1,HasDerivAt (K i t) (K (i+1) t y) y)
    (kdt : ∀ t∈Icc a b,∀ y∈Icc (-1:ℝ) 1,HasDerivAt (fun z => K 0 z y) (Kt t y) t)
    (walls : ∀ i<4,∀ t∈Icc a b,K i t (-1)=0 ∧ K i t 1=0)
    (cj : ∀ i≤4,ContinuousOn (Function.uncurry (J i)) (Icc a b ×ˢ Icc (-1:ℝ) 1))
    (dx : ∀ i<4,∀ t∈Icc a b,∀ y∈Icc (-1:ℝ) 1,HasDerivAt (J i t) (J (i+1) t y) y)
    (dt : ∀ t∈Icc a b,∀ y∈Icc (-1:ℝ) 1,HasDerivAt (fun z => J 0 z y)
      (-(ν*J 4 t y)-η*J 2 t y-J 0 t y*J 1 t y) t) :
    let u := J 0
    let B := fun t y => -(ν*K 4 t y+η*K 2 t y)*u t y+K 1 t y*(u t y)^2/2+Kt t y*u t y
    (∫ y in (-1:ℝ)..1,K 0 b y*u b y-K 0 a y*u a y)=∫ t in a..b,∫ y in (-1:ℝ)..1,B t y := by
  intro u B
  let T := fun t y => -(ν*J 4 t y)-η*J 2 t y-J 0 t y*J 1 t y
  let F := fun t y => K 0 t y*u t y
  let G := fun t y => -ν*(K 0 t y*J 3 t y-K 1 t y*J 2 t y+K 2 t y*J 1 t y-K 3 t y*J 0 t y)-
    η*(K 0 t y*J 1 t y-K 1 t y*J 0 t y)-K 0 t y*(J 0 t y)^2/2
  let f := fun t y => K 0 t y*T t y+Kt t y*u t y
  let g := fun t y => f t y-B t y
  let box := Icc a b ×ˢ Icc (-1:ℝ) 1
  have Cj (i : ℕ) (hi : i≤4) : ContinuousOn (fun z : ℝ × ℝ => J i z.1 z.2) box :=
    (cj i hi).congr (fun z _ => by cases z; rfl)
  have C0 := Cj 0 (by decide)
  have C1 := Cj 1 (by decide)
  have C2 := Cj 2 (by decide)
  have C4 := Cj 4 (by decide)
  have cut (i : ℕ) (hi : i≤4) : ContinuousOn (fun z : ℝ × ℝ => K i z.1 z.2) box := cK i hi
  have temp : ContinuousOn (fun z : ℝ × ℝ => Kt z.1 z.2*u z.1 z.2) box := cKt.mul C0
  have K0 := cut 0 (by decide)
  have K1 := cut 1 (by decide)
  have K2 := cut 2 (by decide)
  have K4 := cut 4 (by decide)
  have ct : ContinuousOn (fun z : ℝ × ℝ => T z.1 z.2) box := by dsimp [T]; fun_prop
  have cf : ContinuousOn (Function.uncurry f) box := (K0.mul ct).add temp
  have cb : ContinuousOn (Function.uncurry B) box := by
    have X := (((continuousOn_const (c:=ν)).mul K4).add ((continuousOn_const (c:=η)).mul K2)).neg.mul C0
    exact (X.add ((K1.mul (C0.pow 2)).div_const 2)).add temp
  have cg : ContinuousOn (Function.uncurry g) box := cf.sub cb
  have ft (t : ℝ) (ht : t∈Icc a b) (y : ℝ) (hy : y∈Icc (-1:ℝ) 1) : HasDerivAt (fun z => F z y) (f t y) t := by
    convert (kdt t ht y hy).mul (dt t ht y hy) using 1
    dsimp only [f,T,u]; ring
  have gx (t : ℝ) (ht : t∈Icc a b) (y : ℝ) (hy : y∈Icc (-1:ℝ) 1) : HasDerivAt (G t) (g t y) y := by
    have h (i j : ℕ) (hi : i<4) (hj : j<4) := (kdx i hi t ht y hy).mul (dx j hj t ht y hy)
    have fourth := ((((h 0 3 (by decide) (by decide)).sub (h 1 2 (by decide) (by decide))).add
      (h 2 1 (by decide) (by decide))).sub (h 3 0 (by decide) (by decide))).const_mul (-ν)
    have second := ((h 0 1 (by decide) (by decide)).sub (h 1 0 (by decide) (by decide))).const_mul η
    have adv := ((kdx 0 (by decide) t ht y hy).mul ((dx 0 (by decide) t ht y hy).pow 2)).div_const 2
    convert (fourth.sub second).sub adv using 1
    dsimp only [g,f,B,T,u]; norm_num; ring
  have edge (t : ℝ) (ht : t∈Icc a b) : G t 1=G t (-1) := by
    dsimp only [G]; simp [fun i (hi : i<4) => (walls i hi t ht).1,fun i (hi : i<4) => (walls i hi t ht).2]
  exact finite_HL_bulk_flux_balance ab (by norm_num) F G f g B cf cg cb ft gx edge
    (fun t _ y _ => by dsimp only [g]; ring)

end KS.Stability
