import KS.Stability.PhysicalSpace.ActualMovingWeightedTrace
import KS.Stability.PhysicalSpace.ActualFiniteAncestorWeight
import KS.Stability.FiniteIntervals.GeometrySameFeet
import KS.Stability.FiniteIntervals.EnvelopeMaterial
import KS.Stability.Estimates.GalileanHeightRectangleBounds

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators Topology

namespace KS.Stability

/-- The actual weak equation and the same finite moving envelope give
a two-ended time identity. The physical observation coordinate and
the moving derivative are retained explicitly. -/
theorem IsPhysicalLinearizedHeight.actual_moving_layered_signed_time_trace {n : ℕ}
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s T : ℝ≥0) (hs₀ : 0 < s)
    (p s₀ : ℝ)
    (P₀ : H1) (P : C(TimeInterval T,H1))
    (hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P) (ρ : Schwartz)
    (hcρ : HasCompactSupport (ρ : ℝ → ℂ)) (hρ : ∀ y, (ρ y).im = 0)
    (χ : ℝ → ℝ) (layer : Fin n → PhysicalFiniteHeightLayer φ hφ)
    {a b u v x h₀ θ₀ : ℝ} {K L : NNReal} (hab : a ≤ b) (huv : u ≤ v)
    (ha : 0 < a) (hs : (s : ℝ) < a) (hb : b < (s : ℝ)+T)
    (hh₀ : 0 < h₀) (hL : 0 < L)
    (hx : x ∈ Ioo (u+4*h₀*(L : ℝ)) (v-4*h₀*(L : ℝ)))
    (hBuf : ∀ y, |y-x| ≤ 4*h₀*(L : ℝ) → y ∈ Icc (u+4*h₀*(L : ℝ)) (v-4*h₀*(L : ℝ)))
    (hTime : ∀ y ∈ Icc u v, LipschitzOnWith K (fun t => physicalKSGalileanHeight φ hφ p s₀ t y) (Icc a b))
    (hSpace : ∀ t ∈ Icc a b, ∀ y ∈ Icc u v, ∀ z ∈ Icc u v,
      |physicalKSGalileanHeight φ hφ p s₀ t y-physicalKSGalileanHeight φ hφ p s₀ t z| ≤ (L : ℝ)*|y-z|)
    (hDeep : ∀ t ∈ Ioo a b, twoFootEnvelopeIn (physicalKSGalileanHeight φ hφ p s₀ t) h₀ u v x <
      physicalKSGalileanHeight φ hφ p s₀ t x) :
    let H := physicalKSGalileanHeight φ hφ p s₀
    let U := physicalKSGalileanVelocity φ hφ p s₀
    let e := fun t y => physicalKSHeightLinearTerm φ hφ t (y+p*(t-s₀))
    let f := finiteClippedEnvelopeGap H hab huv h₀
    let l := fun t => x-gapRayLength f (-1) (t,x)
    let r := fun t => x+gapRayLength f 1 (t,x)
    let w := fun t => (x-l t)/(r t-l t)
    let e_c := fun t => (1-w t)*e t (l t)+w t*e t (r t)
    let d := fun t => deriv (fun y => f (t,y)) x
    let z := fun t => x+p*(t-s₀)
    let A := fun t => ∑ j, (layer j).observe p s₀ x t
    let B := fun t => A t+θ₀*f (t,x)/2
    let V := linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ)
    let F := fun t => χ x*V t (z t)
    let J := fun t => χ x*((linearizedHeightWeakRHS φ hφ s T P (centeredLinearizedHeightKernel ρ (z t)) (t-s)).re+
      p*deriv (V t) (z t))
    let Y := fun t => Real.exp (-B t)*F t
    let W := fun t => Real.exp (-B t)*Y t*J t
      + (-deriv A t + θ₀/2*(U t x*d t-(e t x-e_c t+(d t)^2/2))) *(Y t)^2
      - θ₀/2*finiteClippedEnvelopeGeometry H hab huv h₀ (t,x)*(Y t)^2
    let tₐ : TimeInterval T := ⟨a-(s : ℝ), sub_nonneg.mpr hs.le, by linarith⟩
    let tᵦ : TimeInterval T := ⟨b-(s : ℝ), sub_nonneg.mpr (hs.le.trans hab), by linarith⟩
    IntervalIntegrable W volume a b ∧
      (∫ t in a..b,W t) =
       (Real.exp (-B b)*(χ x*(schwartzTestL2 (centeredLinearizedHeightKernel ρ (z b)) (h1ToL2 (P tᵦ))).re))^2/2-
       (Real.exp (-B a)*(χ x*(schwartzTestL2 (centeredLinearizedHeightKernel ρ (z a)) (h1ToL2 (P tₐ))).re))^2/2 := by
  dsimp only
  let H := physicalKSGalileanHeight φ hφ p s₀
  let U := physicalKSGalileanVelocity φ hφ p s₀
  let e := fun t y => physicalKSHeightLinearTerm φ hφ t (y+p*(t-s₀))
  let f := finiteClippedEnvelopeGap H hab huv h₀
  let l := fun t => x-gapRayLength f (-1) (t,x)
  let r := fun t => x+gapRayLength f 1 (t,x)
  let w := fun t => (x-l t)/(r t-l t)
  let e_c := fun t => (1-w t)*e t (l t)+w t*e t (r t)
  let d := fun t => deriv (fun y => f (t,y)) x
  let z := fun t => x+p*(t-s₀)
  let A := fun t => ∑ j, (layer j).observe p s₀ x t
  let B := fun t => A t+θ₀*f (t,x)/2
  let V := linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ)
  let F := fun t => χ x*V t (z t)
  let J := fun t => χ x*((linearizedHeightWeakRHS φ hφ s T P (centeredLinearizedHeightKernel ρ (z t)) (t-s)).re+
      p*deriv (V t) (z t))
  let Y := fun t => Real.exp (-B t)*F t
  let W := fun t => Real.exp (-B t)*Y t*J t
    + (-deriv A t + θ₀/2*(U t x*d t-(e t x-e_c t+(d t)^2/2))) *(Y t)^2
    - θ₀/2*finiteClippedEnvelopeGeometry H hab huv h₀ (t,x)*(Y t)^2
  let W₀ := fun t => Real.exp (-B t)*Y t*J t
    - deriv B t*(Y t)^2
  have hL₀ : 0 < (L : ℝ) := hL
  obtain ⟨K₁,hAL₀⟩ := physicalFiniteAncestorWeight_time_lipschitz layer p s₀ x
  have hAL : LipschitzOnWith K₁ A (Icc a b) := hAL₀.lipschitzOnWith
  have hFL := finiteClippedEnvelopeGap_time_lipschitz (x := x) H hab huv hh₀ hTime hSpace
  let K₂ : NNReal := ⟨|θ₀/2| * ((K : ℝ)+(K : ℝ)),by positivity⟩
  have hBL : LipschitzOnWith (K₁+K₂) B (Icc a b) := by
    have hLocal : LipschitzOnWith K₂ (fun t => θ₀*f (t,x)/2) (Icc a b) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro τ _ σ _
      have HQ := hFL.dist_le_mul τ σ
      rw [Real.dist_eq,Real.dist_eq,NNReal.coe_add] at HQ
      change |f (τ,x)-f (σ,x)| ≤ _ at HQ
      rw [Real.dist_eq,Real.dist_eq,show θ₀*f (τ,x)/2-θ₀*f (σ,x)/2 =
        (θ₀/2)*(f (τ,x)-f (σ,x)) by ring,abs_mul]
      exact (mul_le_mul_of_nonneg_left HQ (abs_nonneg (θ₀/2))).trans_eq (by
        change |θ₀/2| * (((K : ℝ)+(K : ℝ))*|τ-σ|) =
          (|θ₀/2| * ((K : ℝ)+(K : ℝ)))*|τ-σ|
        ring)
    exact hAL.add hLocal
  obtain ⟨hI,hE⟩ := hP.actual_moving_weighted_time_trace φ hφ s T hs₀ P₀ P ρ hcρ hρ
    p s₀ x (χ x) hab hs hb B hBL
  let Yraw := fun t => Real.exp (-B t)*χ x*V t (z t)
  let Wraw := fun t => Real.exp (-B t)*Yraw t*J t-deriv B t*(Yraw t)^2
  have hY (t : ℝ) : Yraw t = Y t := by dsimp only [Yraw,F,Y]; ring
  have hWr : Wraw = W₀ := by
    funext t
    change Real.exp (-B t)*Yraw t*J t-deriv B t*(Yraw t)^2 = W₀ t
    rw [hY]
  have hM := finiteTwoFoot_ae_material_at_fixed_point huv hh₀ hL₀ hx
    (fun t ht => hSpace t ⟨ht.1.le,ht.2.le⟩)
    (fun y hy => (hTime y hy).mono Ioo_subset_Icc_self)
    (fun t ht y _ => hasDerivAt_physicalKSGalileanHeight_time φ hφ p s₀ (ha.trans ht.1) y)
    (fun t ht y _ => hasDerivAt_physicalKSGalileanHeight_space φ hφ p s₀ t y (ha.trans ht.1))
  have hAnc := hAL.ae_differentiableWithinAt_of_mem_real
  have hb₀ : ∀ᵐ t : ℝ, t ≠ b := by
    apply ae_iff.mpr
    classical
    simpa only [not_not,ofPred_eq_eq_singleton] using measure_singleton (μ := (volume : Measure ℝ)) b
  have hEq : ∀ᵐ t : ℝ, t ∈ uIoc a b → W₀ t = W t := by
    filter_upwards [hM,hAnc,hb₀] with t hm hanc hbne ht
    rw [uIoc_of_le hab] at ht
    have hti : t ∈ Ioo a b := ⟨ht.1,lt_of_le_of_ne ht.2 hbne⟩
    have htI : t ∈ Icc a b := ⟨hti.1.le,hti.2.le⟩
    obtain ⟨l',r',C,pFoot,hlI,hrI,hlx,hxr,hcl,hcr,hall,ht',hx',hId⟩ :=
      hm hti (sub_pos.mpr (hDeep t hti))
    obtain ⟨hL',hR'⟩ := finiteClippedEnvelopeRays_eq_actual_feet hab huv hh₀ hL₀ htI hBuf
      (hSpace t htI) hlx hxr hcl hcr hall
    have hle : l t = l' := by dsimp [l,f]; rw [hL']; ring
    have hre : r t = r' := by dsimp [r,f]; rw [hR']; ring
    have hec : e_c t = (1-(x-l')/(r'-l'))*e t l'+((x-l')/(r'-l'))*e t r' := by
      dsimp only [e_c,w]
      rw [hle,hre]
    have hG := finiteClippedEnvelopeGeometry_eq_actual_feet hab huv hh₀ hL₀ htI hBuf
      (hSpace t htI) hlx hxr hcl hcr hall
    have htN : ∀ᶠ σ in 𝓝 t, σ ∈ Ioo a b := Ioo_mem_nhds hti.1 hti.2
    have hxN : ∀ᶠ y in 𝓝 x, y ∈ Ioo (u+4*h₀*(L : ℝ)) (v-4*h₀*(L : ℝ)) :=
      Ioo_mem_nhds hx.1 hx.2
    have hDf : HasDerivAt (fun σ => f (σ,x)) (e t x-(U t x)^2/2-C) t :=
      ht'.congr_of_eventuallyEq (htN.mono fun σ hσ => finiteClippedEnvelopeGap_eq_buffer hab huv hh₀
        L.coe_nonneg ⟨hσ.1.le,hσ.2.le⟩ ⟨hx.1.le,hx.2.le⟩ (hSpace σ ⟨hσ.1.le,hσ.2.le⟩))
    have hdf : d t = U t x-pFoot :=
      (hx'.congr_of_eventuallyEq (hxN.mono fun y hy => finiteClippedEnvelopeGap_eq_buffer hab huv hh₀
        L.coe_nonneg htI ⟨hy.1.le,hy.2.le⟩ (hSpace t htI))).deriv
    have hA' : DifferentiableAt ℝ A t := (hanc htI).differentiableAt (Icc_mem_nhds hti.1 hti.2)
    have hB := ((hA'.hasDerivAt.fun_add ((hDf.const_mul θ₀).div_const 2))).deriv
    change deriv B t = _ at hB
    change e t x-(U t x)^2/2-C+U t x*(U t x-pFoot) = _ at hId
    dsimp only [W₀,W]
    rw [hB,hdf,hec,hG]
    linear_combination -(θ₀/2)*(Y t)^2*hId
  have I : IntervalIntegrable Wraw volume a b := hI
  rw [hWr] at I
  refine ⟨I.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 hEq),?_⟩
  change (∫ t in a..b,Wraw t) = _ at hE
  rw [hWr] at hE
  have E := (intervalIntegral.integral_congr_ae hEq).symm.trans hE
  change (∫ t in a..b,W t) = _
  convert E using 1
  all_goals
    simp only [mul_assoc]
    rfl


end KS.Stability
