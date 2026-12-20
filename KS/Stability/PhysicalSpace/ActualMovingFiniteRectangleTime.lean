import KS.Stability.PhysicalSpace.ActualMovingLayeredSignedTimeTrace
import KS.Stability.PhysicalSpace.ActualMovingLayeredLimits
import KS.Stability.PhysicalSpace.ActualFiniteMaterialAbsorption

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators

namespace KS.Stability

/-- The receiving rectangle's actual time density, with its material
geometry kept in the same square test as its physical generator. -/
noncomputable def actualMovingFiniteRectangleDensity {n : ℕ}
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T,H1)) (ρ : Schwartz) (χ : ℝ → ℝ)
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (cur : PhysicalFiniteHeightLayer φ hφ)
    (z : ℝ × ℝ) : ℝ :=
  let H := physicalKSGalileanHeight φ hφ cur.speed cur.epoch
  let U := physicalKSGalileanVelocity φ hφ cur.speed cur.epoch
  let e := fun t x => physicalKSHeightLinearTerm φ hφ t (x+cur.speed*(t-cur.epoch))
  let f := finiteClippedEnvelopeGap H cur.hab cur.huv cur.age
  let l := z.2-gapRayLength f (-1) z
  let r := z.2+gapRayLength f 1 z
  let w := (z.2-l)/(r-l)
  let ec := (1-w)*e z.1 l+w*e z.1 r
  let d := deriv (fun y => f (z.1,y)) z.2
  let A := fun t => ∑ i,(j i).observe cur.speed cur.epoch z.2 t
  let B := A z.1+cur.θ*f z/2
  let V := linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ)
  let x := z.2+cur.speed*(z.1-cur.epoch)
  let Y := Real.exp (-B)*(χ z.2*V z.1 x)
  let J := χ z.2*((linearizedHeightWeakRHS φ hφ s T P (centeredLinearizedHeightKernel ρ x) (z.1-s)).re+
    cur.speed*deriv (V z.1) x)
  Real.exp (-B)*Y*J+(-deriv A z.1+cur.θ/2*(U z.1 z.2*d-(e z.1 z.2-ec+d^2/2)))*Y^2-
    cur.θ/2*finiteClippedEnvelopeGeometry H cur.hab cur.huv cur.age z*Y^2

set_option maxHeartbeats 1300000 in
/-- Integrate the genuine moving two-ended identity across a receiving
rectangle. The source, moving finite layers and cutoff are fixed by the
actual solution in the statement. The integrability premise concerns
this exact density on the rectangle. -/
theorem IsPhysicalLinearizedHeight.actual_moving_finite_rectangle_time_balance
    {n : ℕ} (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s T : ℝ≥0) (hs : 0 < s)
    (P₀ : H1) (P : C(TimeInterval T,H1)) (hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P)
    (ρ : Schwartz) (hcρ : HasCompactSupport (ρ : ℝ → ℂ)) (hρ : ∀ y, (ρ y).im = 0)
    (χ : ℝ → ℝ) (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (cur : PhysicalFiniteHeightLayer φ hφ)
    (c d : ℝ) (hcd : c ≤ d) (ha : (s : ℝ) < cur.a) (hb : cur.b < (s : ℝ)+T)
    (hL : 0 < cur.L)
    (hBuf : ∀ x ∈ Icc c d,
      x ∈ Ioo (cur.u+4*cur.age*(cur.L : ℝ)) (cur.v-4*cur.age*(cur.L : ℝ)) ∧
      ∀ y, |y-x| ≤ 4*cur.age*(cur.L : ℝ) →
        y ∈ Icc (cur.u+4*cur.age*(cur.L : ℝ)) (cur.v-4*cur.age*(cur.L : ℝ)))
    (hDeep : ∀ t ∈ Ioo cur.a cur.b, ∀ x ∈ Icc c d,
      twoFootEnvelopeIn (physicalKSGalileanHeight φ hφ cur.speed cur.epoch t) cur.age cur.u cur.v x <
        physicalKSGalileanHeight φ hφ cur.speed cur.epoch t x) :
    let F := actualMovingFiniteRectangleDensity φ hφ s T P₀ P ρ χ j cur
    let B := fun t x => (∑ i,(j i).observe cur.speed cur.epoch x t)+
      cur.θ*cur.bareObservation cur.speed cur.epoch t x/2
    let V := linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ)
    let Y := fun t x => Real.exp (-B t x)*(χ x*V t (x+cur.speed*(t-cur.epoch)))
    Integrable F ((volume.restrict (Ioc cur.a cur.b)).prod (volume.restrict (Ioc c d))) →
    (∫ t in cur.a..cur.b, ∫ x in c..d,F (t,x)) =
      ∫ x in c..d,(Y cur.b x)^2/2-(Y cur.a x)^2/2 := by
  dsimp only
  intro hI
  let a := cur.a
  let b := cur.b
  let F := actualMovingFiniteRectangleDensity φ hφ s T P₀ P ρ χ j cur
  let B := fun t x => (∑ i,(j i).observe cur.speed cur.epoch x t)+
    cur.θ*cur.bareObservation cur.speed cur.epoch t x/2
  let V := linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ)
  let Y := fun t x => Real.exp (-B t x)*(χ x*V t (x+cur.speed*(t-cur.epoch)))
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  let ν := (volume : Measure ℝ).restrict (Ioc c d)
  have hStart : 0 < a := (show 0 ≤ (s : ℝ) from s.property).trans_lt ha
  change (∫ t in a..b, ∫ x in c..d,F (t,x)) =
    ∫ x in c..d,(Y b x)^2/2-(Y a x)^2/2
  rw [intervalIntegral.integral_of_le cur.hab,intervalIntegral.integral_of_le hcd]
  simp_rw [intervalIntegral.integral_of_le hcd]
  change (∫ t, ∫ x,F (t,x) ∂ν ∂μ) = ∫ x,(Y b x)^2/2-(Y a x)^2/2 ∂ν
  have H := integral_integral_swap (μ := μ) (ν := ν) (f := fun t x => F (t,x)) hI
  rw [H]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hxI : x ∈ Icc c d := ⟨hx.1.le,hx.2⟩
  have H := (hP.actual_moving_layered_signed_time_trace φ hφ s T hs cur.speed cur.epoch P₀ P ρ hcρ hρ χ j (θ₀ := cur.θ)
    cur.hab cur.huv hStart ha hb cur.hAge hL (hBuf x hxI).1 (hBuf x hxI).2
    cur.timeLip cur.spaceLip (fun t ht => hDeep t ht x hxI)).2
  let a₀ : TimeInterval T := ⟨a-(s : ℝ),by linarith,by linarith only [cur.hab,hb]⟩
  let b₀ : TimeInterval T := ⟨b-(s : ℝ),by linarith only [cur.hab,ha],by linarith⟩
  have hA : (s : ℝ)+(a₀ : ℝ)=a := by dsimp [a₀]; ring
  have hB : (s : ℝ)+(b₀ : ℝ)=b := by dsimp [b₀]; ring
  have hVa := hP.regularizedValue_at φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ) a₀
    (x+cur.speed*(a-cur.epoch))
  have hVb := hP.regularizedValue_at φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ) b₀
    (x+cur.speed*(b-cur.epoch))
  rw [hA] at hVa
  rw [hB] at hVb
  have hbare (t : ℝ) : cur.bareObservation cur.speed cur.epoch t x =
      finiteClippedEnvelopeGap (physicalKSGalileanHeight φ hφ cur.speed cur.epoch) cur.hab cur.huv cur.age (t,x) := by
    unfold PhysicalFiniteHeightLayer.bareObservation
    rw [add_sub_cancel_right]
  rw [←intervalIntegral.integral_of_le cur.hab]
  change (∫ t in a..b,F (t,x)) = _
  change (∫ t in a..b,F (t,x)) = _ at H
  simpa only [Y,B,hbare,V,hVa,hVb] using H


end KS.Stability
