import KS.Stability.PhysicalSpace.ActualMovingMollifierRectangleTraces
import KS.Stability.PhysicalSpace.ActualMovingFiniteRectangleSpatialSlice

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators

namespace KS.Stability

/-- The clamped energy density integrated on the receiving slice,
with the original quadratic spatial form, signed material part and
the true two source remainders. -/
noncomputable def actualMovingFiniteRectangleSpatialEnergy
    {n : ℕ} (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T,H1)) (ρ : Schwartz) (χ : ℝ → ℝ)
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (cur : PhysicalFiniteHeightLayer φ hφ)
    (c d t : ℝ) : ℝ :=
  let p := cur.speed
  let s₀ := cur.epoch
  let τ := Set.projIcc 0 (T : ℝ) T.property (t-(s : ℝ))
  let V := linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ) t
  let Vₚ := fun x => V (x+p*(t-s₀))
  let W := fun x => χ x*Vₚ x
  let j' := Fin.cons (α := fun _ => PhysicalFiniteHeightLayer φ hφ) cur j
  let B := fun x => ∑ i,(j' i).observe p s₀ x t
  let Y := fun x => Real.exp (-B x)*W x
  let A := deriv B
  let Q := fun x => Real.exp (-B x)*Y x
  let U := physicalKSHeightSlope φ hφ t
  let Uₚ := physicalKSGalileanVelocity φ hφ p s₀ t
  let R := fun x => χ x*centeredLinearizedHeightDriftError ρ U
      (fun y => ((h1D1 (P τ)) y).re) (x+p*(t-s₀))+linearizedHeightCutoffSource χ Vₚ Uₚ x
  (∫ x in c..d,-((deriv (deriv Y) x+A x^2*Y x)^2)+
    (2*A x*deriv Y x+deriv A x*Y x)^2+deriv Y x^2-(A x*Y x)^2)+
  (∫ x in c..d,(deriv Uₚ x/2-Uₚ x*A x)*(Y x)^2)+(∫ x in c..d,R x*Q x)+
  (∫ x in c..d,actualMovingFiniteRectangleMaterial φ hφ j cur (t,x)*(Y x)^2)

/-- The finite receiving rectangle energy identity for the same
true primitive with the actual unit-mass mollifier. All time traces
and true shell sources are explicit in this integrated identity. -/
theorem IsPhysicalLinearizedHeight.actual_moving_mollifier_rectangle_energy_balance
    {n : ℕ} (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s T : ℝ≥0) (hs : 0 < s)
    (P₀ : H1) (P : C(TimeInterval T,H1)) (hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P)
    (ε : ℝ) (hε : 0 < ε) (χ : ℝ → ℝ) (hχ : ContDiff ℝ 4 χ)
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (cur : PhysicalFiniteHeightLayer φ hφ)
    (c d : ℝ) (hcd : c < d) (ha : (s : ℝ) < cur.a) (hb : cur.b < (s : ℝ)+T)
    (hc : χ c=0) (hd : χ d=0) (hc₁ : deriv χ c=0) (hd₁ : deriv χ d=0) (hL : 0 < cur.L)
    (hCur : ∀ x ∈ Icc c d,
      x ∈ Ioo (cur.u+4*cur.age*(cur.L : ℝ)) (cur.v-4*cur.age*(cur.L : ℝ)) ∧
      ∀ y, |y-x| ≤ 4*cur.age*(cur.L : ℝ) →
        y ∈ Icc (cur.u+4*cur.age*(cur.L : ℝ)) (cur.v-4*cur.age*(cur.L : ℝ)))
    (hDeep : ∀ t ∈ Ioo cur.a cur.b, ∀ x ∈ Icc c d,
      twoFootEnvelopeIn (physicalKSGalileanHeight φ hφ cur.speed cur.epoch t) cur.age cur.u cur.v x <
        physicalKSGalileanHeight φ hφ cur.speed cur.epoch t x)
    (hAncTime : ∀ t ∈ Ioo cur.a cur.b, ∀ i, t ∈ Icc (j i).a (j i).b)
    (hAncBox : ∀ t ∈ Ioo cur.a cur.b, ∀ i x, x ∈ Icc c d →
      x+cur.speed*(t-cur.epoch)-(j i).speed*(t-(j i).epoch) ∈
        Ioo ((j i).u+4*(j i).age*((j i).L : ℝ)) ((j i).v-4*(j i).age*((j i).L : ℝ))) :
    let ρ := physicalLinearizedHeightMollifier ε hε
    let B := fun t x => (∑ i,(j i).observe cur.speed cur.epoch x t)+
      cur.θ*cur.bareObservation cur.speed cur.epoch t x/2
    let V := linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ)
    let Y := fun t x => Real.exp (-B t x)*(χ x*V t (x+cur.speed*(t-cur.epoch)))
    (∫ t in cur.a..cur.b,actualMovingFiniteRectangleSpatialEnergy φ hφ s T P₀ P ρ χ j cur c d t) =
      ∫ x in c..d,(Y cur.b x)^2/2-(Y cur.a x)^2/2 := by
  let ρ := physicalLinearizedHeightMollifier ε hε
  let j' := Fin.cons (α := fun _ => PhysicalFiniteHeightLayer φ hφ) cur j
  let F := actualMovingFiniteRectangleDensity φ hφ s T P₀ P ρ χ j cur
  let G := actualMovingFiniteRectangleSpatialEnergy φ hφ s T P₀ P ρ χ j cur c d
  have E := hP.actual_moving_mollifier_rectangle_energy_traces φ hφ s T hs P₀ P ε hε χ hχ.continuous
    j cur c d hcd.le ha hb hL hCur hDeep
  refine Eq.trans ?_ E
  apply intervalIntegral.integral_congr_ae
  have hNe : ∀ᵐ t : ℝ, t ≠ cur.b := ae_iff.mpr (by
    classical
    simpa only [not_not,ofPred_eq_eq_singleton] using measure_singleton (μ := (volume : Measure ℝ)) cur.b)
  filter_upwards [hNe] with t hn ht
  rw [uIoc_of_le cur.hab] at ht
  have htI : t ∈ Ioo cur.a cur.b := ⟨ht.1,lt_of_le_of_ne ht.2 hn⟩
  have hstart : (s : ℝ) < t := ha.trans ht.1
  have hstop : t < (s : ℝ)+(T : ℝ) := ht.2.trans_lt hb
  have hτI : t-(s : ℝ) ∈ Icc 0 (T : ℝ) :=
    ⟨sub_nonneg.mpr hstart.le,by linarith only [hstop]⟩
  let τ := Set.projIcc 0 (T : ℝ) T.property (t-(s : ℝ))
  have hτv : (τ : ℝ)=t-(s : ℝ) :=
    congrArg Subtype.val (Set.projIcc_of_mem (a := (0 : ℝ)) (b := (T : ℝ)) T.property hτI)
  have hτt : (s : ℝ)+(τ : ℝ)=t := by rw [hτv]; ring
  have hτ₀ : 0 < (τ : ℝ) := by rw [hτv]; linarith only [hstart]
  have hτT : (τ : ℝ) < T := by rw [hτv]; linarith only [hstop]
  have hw (i : Fin (n+1)) : (s : ℝ)+(τ : ℝ) ∈ Icc (j' i).a (j' i).b := by
    rw [hτt]
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa only [j',Fin.cons_zero] using ⟨ht.1.le,ht.2⟩
    · simpa only [j',Fin.cons_succ] using hAncTime t htI k
  have hbox (i : Fin (n+1)) (x : ℝ) (hx : x ∈ Icc c d) :
      x+cur.speed*((s : ℝ)+(τ : ℝ)-cur.epoch)-(j' i).speed*((s : ℝ)+(τ : ℝ)-(j' i).epoch) ∈
        Ioo ((j' i).u+4*(j' i).age*((j' i).L : ℝ)) ((j' i).v-4*(j' i).age*((j' i).L : ℝ)) := by
    rw [hτt]
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa only [j',Fin.cons_zero,add_sub_cancel_right] using (hCur x hx).1
    · simpa only [j',Fin.cons_succ] using hAncBox t htI k x hx
  have hA : 0 < cur.a := (show 0 ≤ (s : ℝ) from s.property).trans_lt ha
  have H := hP.actual_moving_rectangle_spatial_slice φ hφ s T hs P₀ P τ hτ₀ hτT ε hε j cur
    c d hA hcd hw hbox χ hχ hc hd hc₁ hd₁
  dsimp only at H
  rw [hτt] at H
  change G t = ∫ x in c..d,F (t,x)
  exact H.symm


end KS.Stability
