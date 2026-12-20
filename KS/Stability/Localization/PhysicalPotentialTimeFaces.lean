import KS.Stability.FiniteIntervals.ProtectedHLSlowHeight
import KS.Stability.Localization.DissipationPhysical
open Set MeasureTheory SchwartzMap Filter
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- On the physical compact rectangle a local average of the actual
potential has a time derivative tested only against velocity and square
velocity. The integration constant is the same at both time faces. -/
theorem local_physical_potential_time_faces (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p epoch x₀ r L a b : ℝ) (lp : 0<L) (ab : a≤b) (pos : ∀ t∈Icc a b,0<epoch+r^4*(L*t))
    (k : ℕ → ℝ → ℝ) (ck : ∀ i≤3,Continuous (k i))
    (dk : ∀ i<3,∀ y∈Icc (-1:ℝ) 1,HasDerivAt (k i) (k (i+1) y) y)
    (wall : ∀ i<3,k i (-1)=0 ∧ k i 1=0) :
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    let H := finiteProtectedHLSlowHeight φ hφ p epoch x₀ r L
    let ν := (L^3)⁻¹
    let η := r^2/L
    (∫ y in (-1:ℝ)..1,k 0 y*H b y-k 0 y*H a y)=
      ∫ t in a..b,∫ y in (-1:ℝ)..1,-k 0 y*(U t y)^2/2+(ν*k 3 y+η*k 1 y)*U t y := by
  intro U H ν η
  let V := fun i : ℕ => fun t : ℝ => iteratedDeriv i (U t)
  let v := fun t y => -(U t y)^2/2-ν*V 3 t y-η*V 1 t y
  let box := Icc a b ×ˢ Icc (-1:ℝ) 1
  let F := fun t y => k 0 y*H t y
  let f := fun t y => k 0 y*v t y
  let G := fun t y => -ν*(k 0 y*V 2 t y-k 1 y*V 1 t y+k 2 y*U t y)-η*k 0 y*U t y
  let B := fun t y => -k 0 y*(U t y)^2/2+(ν*k 3 y+η*k 1 y)*U t y
  let g := fun t y => f t y-B t y
  have Cj (i : ℕ) (hi : i≤4) : ContinuousOn (fun z : ℝ×ℝ => V i z.1 z.2) box :=
    finite_HL_joint_slow_jet φ hφ (p:=p) (x₀:=x₀) (l:=(-1:ℝ)) (h:=1) pos i hi
  have C0 : ContinuousOn (fun z : ℝ×ℝ => U z.1 z.2) box := by simpa only [V,iteratedDeriv_zero] using Cj 0 (by decide)
  have cut (i : ℕ) (hi : i≤3) : ContinuousOn (fun z : ℝ×ℝ => k i z.2) box := ((ck i hi).comp continuous_snd).continuousOn
  have cv : ContinuousOn (Function.uncurry v) box :=
    ((((C0.pow 2).neg.div_const 2).sub (continuousOn_const.mul (Cj 3 (by decide)))).sub (continuousOn_const.mul (Cj 1 (by decide))))
  have cf : ContinuousOn (Function.uncurry f) box := (cut 0 (by decide)).mul cv
  have cb : ContinuousOn (Function.uncurry B) box := ((((cut 0 (by decide)).neg.mul (C0.pow 2)).div_const 2).add
    (((continuousOn_const.mul (cut 3 (by decide))).add (continuousOn_const.mul (cut 1 (by decide)))).mul C0))
  have ft (t : ℝ) (ht : t∈Icc a b) (y : ℝ) (_ : y∈Icc (-1:ℝ) 1) : HasDerivAt (fun z => F z y) (f t y) t := by
    have d := hasDerivAt_finiteProtectedHLSlowHeight_time φ hφ (p:=p) (x₀:=x₀) lp (pos t ht) y
    simpa only [F,f,v,V,ν,η,iteratedDeriv_one] using d.const_mul (k 0 y)
  have gx (t : ℝ) (ht : t∈Icc a b) (y : ℝ) (hy : y∈Icc (-1:ℝ) 1) : HasDerivAt (G t) (g t y) y := by
    have hc := finiteProtectedHLSlowVelocity_space_smooth φ hφ (p:=p) (x₀:=x₀) (pos t ht)
    have D (i : ℕ) (hi : i<4) : HasDerivAt (V i t) (V (i+1) t y) y := by
      simpa only [V,iteratedDeriv_succ] using (hc.differentiable_iteratedDeriv i (by exact_mod_cast hi) y).hasDerivAt
    have h (i j : ℕ) (hi : i<3) (hj : j<4) := (dk i hi y hy).mul (D j hj)
    have A := (((h 0 2 (by decide) (by decide)).sub (h 1 1 (by decide) (by decide))).add (h 2 0 (by decide) (by decide))).const_mul (-ν)
    have Z := (h 0 0 (by decide) (by decide)).const_mul η
    convert A.sub Z using 1
    · funext x; simp only [G,V,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,iteratedDeriv_zero]; ring
    · dsimp only [g,f,B,v,V]; norm_num [iteratedDeriv_zero]; ring
  have edges (t : ℝ) (_ : t∈Icc a b) : G t 1=G t (-1) := by
    dsimp only [G]; simp [fun i (hi : i<3) => (wall i hi).1,fun i (hi : i<3) => (wall i hi).2]
  exact finite_HL_bulk_flux_balance ab (by norm_num) F G f g B cf (cf.sub cb) cb ft gx edges
    (fun t _ y _ => by dsimp only [g]; ring)
end KS.Stability
