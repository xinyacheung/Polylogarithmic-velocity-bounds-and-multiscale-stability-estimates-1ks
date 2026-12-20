import KS.Stability.Localization.InteractionActualReduced
import KS.Stability.Localization.InteractionTimeCurrent
import KS.Stability.Localization.InteractionJointShift
import KS.Stability.Localization.InteractionRemainderJoint
import KS.Stability.Localization.InteractionBox
import KS.Stability.Localization.DissipationCore
open Set MeasureTheory SchwartzMap
namespace KS.Stability
set_option maxHeartbeats 1600000
/-- Exact positive quartic interaction on a real finite KS box. All
third-order terms have already been moved into finite side fluxes that
vanish at both endpoints. The remainder contains only true jets 0,1,2. -/
theorem local_interaction_actual_box (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p epoch x₀ r L a b l h : ℝ} (lp : 0<L) (ab : a≤b) (lh : l≤h) (htime : ∀ t∈Icc a b,0<epoch+r^4*(L*t))
    (ℓ : ℝ) (ψ ψ' ψ'' : ℝ→ℝ) (hψ : ∀ x∈Icc l h,HasDerivAt ψ (ψ' x) x)
    (hψ' : ∀ x∈Icc l h,HasDerivAt ψ' (ψ'' x) x) (cψ'' : ContinuousOn ψ'' (Icc l h))
    (edge : ψ l=0 ∧ ψ h=0 ∧ ψ' l=0 ∧ ψ' h=0) :
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    let F := finiteProtectedHLSlowHeight φ hφ p epoch x₀ r L
    let ν := (L^3)⁻¹
    let η := r^2/L
    let E := fun t x => (U t x)^2/2
    let δ := localIncrement ℓ
    let Q := fun t x => ψ x*(δ U t x)^4/12
    let M := fun t x => ψ x*δ F t x*δ E t x
    let R := fun t x => localInteractionRemainder ν η (ψ x) (ψ' x) (ψ'' x) (δ F t x)
      (fun i => iteratedDeriv i (U t) x) (fun i => iteratedDeriv i (U t) (x+ℓ))
    IntervalIntegrable (fun t => ∫ x in l..h,R t x) volume a b ∧
    (∫ t in a..b,∫ x in l..h,Q t x)=(∫ x in l..h,M b x)-(∫ x in l..h,M a x)-(∫ t in a..b,∫ x in l..h,R t x) := by
  intro U F ν η E δ Q M R
  let box := Icc a b ×ˢ Icc l h
  let f := localKSFlux U ν η
  let g := localKSEntropyFlux U ν η
  let D := localKSEntropyTime U ν η
  let T := fun t x => ψ x*((-δ f t x)*δ E t x+δ F t x*δ D t x)
  let G := fun t x => T t x-Q t x-R t x
  let u := fun t i y => iteratedDeriv i (U t) y
  let v := fun t i y => u t i (y+ℓ)
  let W := fun t y => -(ψ y*δ F t y*δ g t y)+localInteractionCorrection ν ψ ψ' (δ F t) (u t) (v t) y
  have H (s : ℝ) := local_slow_shift_joint φ hφ (p:=p) (x₀:=x₀) (l:=l) (h:=h) lp htime s
  have H0 : ContinuousOn (fun z : ℝ×ℝ => F z.1 z.2) box := by simpa only [add_zero] using (H 0).1
  have Hs : ContinuousOn (fun z : ℝ×ℝ => F z.1 (z.2+ℓ)) box := (H ℓ).1
  have J0 (i : ℕ) (hi : i≤4) : ContinuousOn (fun z : ℝ×ℝ => u z.1 i z.2) box := by
    simpa only [u,add_zero] using (H 0).2 i hi
  have Js (i : ℕ) (hi : i≤4) : ContinuousOn (fun z : ℝ×ℝ => v z.1 i z.2) box := (H ℓ).2 i hi
  have proj (k : ℝ→ℝ) (ck : ContinuousOn k (Icc l h)) : ContinuousOn (fun z : ℝ×ℝ => k z.2) box :=
    ck.comp continuous_snd.continuousOn (fun _ hz => hz.2)
  have ψ₀ := proj ψ (fun x hx => (hψ x hx).continuousAt.continuousWithinAt)
  have ψ₁ := proj ψ' (fun x hx => (hψ' x hx).continuousAt.continuousWithinAt)
  have ψ₂ := proj ψ'' cψ''
  have Fδ : ContinuousOn (fun z : ℝ×ℝ => δ F z.1 z.2) box := Hs.sub H0
  have u0 : ContinuousOn (fun z : ℝ×ℝ => U z.1 z.2) box := by simpa only [u,iteratedDeriv_zero] using J0 0 (by decide)
  have v0 : ContinuousOn (fun z : ℝ×ℝ => U z.1 (z.2+ℓ)) box := by simpa only [u,v,iteratedDeriv_zero] using Js 0 (by decide)
  have u1 : ContinuousOn (fun z : ℝ×ℝ => deriv (U z.1) z.2) box := by simpa only [u,iteratedDeriv_one] using J0 1 (by decide)
  have v1 : ContinuousOn (fun z : ℝ×ℝ => deriv (U z.1) (z.2+ℓ)) box := by simpa only [u,v,iteratedDeriv_one] using Js 1 (by decide)
  have u2 := J0 2 (by decide)
  have u3 := J0 3 (by decide)
  have u4 := J0 4 (by decide)
  have v2 := Js 2 (by decide)
  have v3 := Js 3 (by decide)
  have v4 := Js 4 (by decide)
  have Eδ : ContinuousOn (fun z : ℝ×ℝ => δ E z.1 z.2) box := ((v0.pow 2).div_const 2).sub ((u0.pow 2).div_const 2)
  have fδ : ContinuousOn (fun z : ℝ×ℝ => δ f z.1 z.2) box :=
    ((((v0.pow 2).div_const 2).add ((continuousOn_const (c:=ν)).mul v3)).add ((continuousOn_const (c:=η)).mul v1)).sub
      ((((u0.pow 2).div_const 2).add ((continuousOn_const (c:=ν)).mul u3)).add ((continuousOn_const (c:=η)).mul u1))
  have Dδ : ContinuousOn (fun z : ℝ×ℝ => δ D z.1 z.2) box :=
    (v0.mul ((((continuousOn_const (c:= -ν)).mul v4).sub ((continuousOn_const (c:=η)).mul v2)).sub (v0.mul v1))).sub
      (u0.mul ((((continuousOn_const (c:= -ν)).mul u4).sub ((continuousOn_const (c:=η)).mul u2)).sub (u0.mul u1)))
  have ct : ContinuousOn (Function.uncurry T) box := ψ₀.mul ((fδ.neg.mul Eδ).add (Fδ.mul Dδ))
  have cq : ContinuousOn (Function.uncurry Q) box := (ψ₀.mul ((v0.sub u0).pow 4)).div_const 12
  have cr : ContinuousOn (Function.uncurry R) box :=
    local_interaction_remainder_cont ν η (fun z : ℝ×ℝ => ψ z.2) (fun z => ψ' z.2) (fun z => ψ'' z.2) (fun z => δ F z.1 z.2)
      (fun i z => u z.1 i z.2) (fun i z => v z.1 i z.2) ψ₀ ψ₁ ψ₂ Fδ (fun i hi => J0 i (by omega)) (fun i hi => Js i (by omega))
  have cg : ContinuousOn (Function.uncurry G) box := (ct.sub cq).sub cr
  have A (t : ℝ) (ht : t∈Icc a b) (x : ℝ) : HasDerivAt (fun z => M z x) (T t x) t :=
    local_interaction_time_current φ hφ (p:=p) (x₀:=x₀) lp (htime t ht) x ℓ (ψ x)
  refine ⟨local_box_time_integrable ab lh R cr,?_⟩
  have cm : ContinuousOn (Function.uncurry M) box := (ψ₀.mul Fδ).mul Eδ
  have mi := (finite_HL_rectangle_integrals ab lh M cm).2.2.1
  rw [←intervalIntegral.integral_sub (mi b ⟨ab,le_rfl⟩) (mi a ⟨le_rfl,ab⟩)]
  apply local_interaction_box ab lh M G W Q R cg cq cr
  · intro t ht x hx
    apply (A t ht x).congr_deriv
    dsimp only [G]; ring
  · intro t ht x hx
    have d := local_interaction_actual_reduced φ hφ (p:=p) (x₀:=x₀) lp (htime t ht) x ℓ ψ ψ' (ψ'' x) (hψ x hx) (hψ' x hx)
    change HasDerivAt (fun z => M z x) (deriv (W t) x+Q t x+R t x) t ∧ DifferentiableAt ℝ (W t) x at d
    apply d.2.hasDerivAt.congr_deriv
    dsimp only [G]; linarith only [d.1.unique (A t ht x)]
  · intro t ht
    dsimp only [W,localInteractionCorrection]
    rw [edge.1,edge.2.1,edge.2.2.1,edge.2.2.2]; ring
end KS.Stability