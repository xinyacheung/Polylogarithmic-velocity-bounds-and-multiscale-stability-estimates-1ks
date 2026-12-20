import KS.Stability.FiniteIntervals.ProtectedHLTime

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology

namespace KS.Stability

/-- The coarse time modulus is supplied by the actual protected KS past.
It is only an endpoint/short-age input, not a replacement for D=-e at
an interior spacetime contact. -/
theorem physicalKS_finiteProtectedHL_time_of_protected_amplitude :
    ∃ B : ℝ, 1≤B ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (p epoch : ℝ) {a b u v x r : ℝ},
      a<b → 0<r → r^2≤1 → 0<a-4*r^4 →
      (∀ t∈Icc (a-4*r^4) b,∀ y∈Icc (u-8*r) (v+8*r),
        |physicalKSGalileanVelocity φ hφ p epoch t y|≤(r^3)⁻¹) →
      x∈Icc u v →
      let M := (r^3)⁻¹
      let H := physicalKSGalileanHeight φ hφ p epoch
      ∀ t∈Ico a b,∀ s∈Ico a b,
        |finiteProtectedHLDeficit H u v a b x t-
          finiteProtectedHLDeficit H u v a b x s|
          ≤(B/r^4+B/r^6+M^2)*|t-s| := by
  obtain ⟨B,hB,HB⟩ := physicalKS_galilean_rectangle_jets_of_protected_amplitude
  refine ⟨B,hB,?_⟩
  intro φ hφ p epoch a b u v x r _hab hr hr₁ hpast hAmp hx
  dsimp only
  let M := (r^3)⁻¹
  have ha : 0<a := hpast.trans_le (sub_le_self _ (by positivity))
  have hJ (t : ℝ) (ht : t∈Icc a b) (y : ℝ) (hy : y∈Icc u v) :
      |physicalKSGalileanVelocity φ hφ p epoch t y|≤M ∧
      |deriv (physicalKSHeightSlope φ hφ t) (y+p*(t-epoch))|≤B/r^4 ∧
      |iteratedDeriv 3 (physicalKSHeightSlope φ hφ t) (y+p*(t-epoch))|≤B/r^6 := by
    refine ⟨hAmp t ⟨by linarith only [ht.1,pow_nonneg hr.le 4],ht.2⟩ y
      ⟨by linarith only [hy.1,hr.le],by linarith only [hy.2,hr.le]⟩,?_⟩
    have H := HB φ hφ p epoch hr hr₁ hpast hAmp t ht y hy
    exact ⟨by simpa only [iteratedDeriv_one] using H 1 (by decide),
      by simpa only [] using H 3 (by decide)⟩
  obtain ⟨hS,hT⟩ := physicalKS_galilean_height_rectangle_bounds φ hφ p epoch ha hJ
  intro t ht s hs
  have H := finiteProtectedHLDeficit_time_bound (by dsimp [M]; positivity : 0≤M) hx
    (fun z hz => hS z ⟨hz.1,hz.2.le⟩)
    (fun z hz w hw => hT z ⟨hz.1,hz.2.le⟩ w ⟨hw.1,hw.2.le⟩) ht hs
  convert H using 1; dsimp only [M]; ring


end KS.Stability
