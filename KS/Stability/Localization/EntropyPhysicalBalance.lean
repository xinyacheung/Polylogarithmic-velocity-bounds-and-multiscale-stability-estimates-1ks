import KS.Stability.Localization.EntropyTestBalance
import KS.Stability.Localization.DissipationPhysical
open Set MeasureTheory SchwartzMap Filter
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Tested entropy identity for the actual hyperbolic solution on a finite
positive-time rectangle, with zero temporal and spatial test faces. -/
theorem local_entropy_physical_balance (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p epoch x₀ r L a b : ℝ) (lp : 0<L) (ab : a≤b)
    (pos : ∀ s∈Icc a b,0<epoch+r^4*(L*s))
    (K : ℕ → ℝ → ℝ → ℝ) (Kt : ℝ → ℝ → ℝ)
    (cK : ∀ i≤4,ContinuousOn (Function.uncurry (K i)) (Icc a b ×ˢ Icc (-1:ℝ) 1))
    (cKt : ContinuousOn (Function.uncurry Kt) (Icc a b ×ˢ Icc (-1:ℝ) 1))
    (kdx : ∀ i<4,∀ t∈Icc a b,∀ y∈Icc (-1:ℝ) 1,HasDerivAt (K i t) (K (i+1) t y) y)
    (kdt : ∀ t∈Icc a b,∀ y∈Icc (-1:ℝ) 1,HasDerivAt (fun z => K 0 z y) (Kt t y) t)
    (walls : ∀ i<4,∀ t∈Icc a b,K i t (-1)=0 ∧ K i t 1=0)
    (faces : ∀ y,K 0 b y=0 ∧ K 0 a y=0) :
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    let d := fun t => iteratedDeriv 2 (U t)
    let ν := (L^3)⁻¹
    let η := r^2/L
    (∫ t in a..b,∫ y in (-1:ℝ)..1,
      -ν*K 0 t y*(d t y)^2-(2*ν*K 2 t y+η*K 0 t y)*U t y*d t y+
      ν*K 4 t y*(U t y)^2/2+K 1 t y*(U t y)^3/3+Kt t y*(U t y)^2/2)=0 := by
  intro U d ν η
  let V := fun i : ℕ => fun t : ℝ => iteratedDeriv i (U t)
  have cj (i : ℕ) (hi : i≤4) : ContinuousOn (Function.uncurry (V i)) (Icc a b ×ˢ Icc (-1:ℝ) 1) :=
    (finite_HL_joint_slow_jet φ hφ (p:=p) (x₀:=x₀) (l:=(-1:ℝ)) (h:=1) pos i hi).congr (fun z _ => by cases z; rfl)
  have dx (i : ℕ) (hi : i<4) (t : ℝ) (ht : t∈Icc a b) (y : ℝ) (_ : y∈Icc (-1:ℝ) 1) :
      HasDerivAt (V i t) (V (i+1) t y) y := by
    have hc := finiteProtectedHLSlowVelocity_space_smooth φ hφ (p:=p) (x₀:=x₀) (pos t ht)
    simpa only [V,iteratedDeriv_succ] using (hc.differentiable_iteratedDeriv i (by exact_mod_cast hi) y).hasDerivAt
  have dt (t : ℝ) (ht : t∈Icc a b) (y : ℝ) (_ : y∈Icc (-1:ℝ) 1) :
      HasDerivAt (fun z => V 0 z y) (-(ν*V 4 t y)-η*V 2 t y-V 0 t y*V 1 t y) t := by
    simpa only [V,ν,η,iteratedDeriv_zero,iteratedDeriv_one,neg_mul] using
      hasDerivAt_finiteProtectedHLSlowVelocity_PDE φ hφ (p:=p) (x₀:=x₀) lp (pos t ht) y
  have H := local_entropy_test_balance V K Kt ν η a b ab cK cKt kdx kdt walls cj dx dt
  simpa only [V,d,iteratedDeriv_zero,fun y => (faces y).1,fun y => (faces y).2,zero_mul,zero_div,sub_self,intervalIntegral.integral_zero] using H.symm

end KS.Stability
