import KS.Stability.PhysicalSpace.ActualGalileanRectangleJets
import KS.Stability.Estimates.GalileanHeightRectangleBounds
import KS.Stability.FiniteIntervals.DeepColumnVolume

open Set Filter MeasureTheory
open scoped NNReal

namespace KS.Stability

/-- On the physical deep column, compute the geometric payment using
the same time-space density and the same finite-domain observation.
All background bounds come from the single actual extended rectangle. -/
theorem physicalKS_finite_deep_column_volume_of_protected_amplitude :
    ∃ B ≥ 1, ∀ (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (p s : ℝ)
      {a b u v c d h x₀ r X R θ : ℝ} (hab : a ≤ b) (huv : u ≤ v),
      0 < h → 0 < r → r^2 ≤ 1 → 0 < a-4*r^4 → 0 < X → 0 ≤ θ →
      let M := (r^3)⁻¹
      let K := B/r^4+B/r^6+M^2/2
      let H := physicalKSGalileanHeight φ hφ p s
      x₀ ∈ Icc (u+4*h*M) (v-4*h*M) →
      Icc c d ⊆ Icc (u+4*h*M) (v-4*h*M) →
      (∀ x ∈ Icc c d, |x-x₀| ≤ R) →
      (∀ t ∈ Icc (a-4*r^4) b, ∀ x ∈ Icc (u-8*r) (v+8*r),
        |physicalKSGalileanVelocity φ hφ p s t x| ≤ M) →
      X ≤ H b x₀-twoFootEnvelopeIn (H b) h u v x₀ →
      2*K*(b-a)+2*M*R ≤ X/2 →
      ∀ Y : ℝ × ℝ → ℝ, IntegrableOn (fun z => (Y z)^2) (Icc a b ×ˢ Icc c d) →
      (θ/2*((X/2)^2/(8*h^2*M^2)))*(∫ z in Icc a b ×ˢ Icc c d,(Y z)^2) ≤
        ∫ z in Icc a b ×ˢ Icc c d, θ/2*finiteClippedEnvelopeGeometry H hab huv h z*(Y z)^2 := by
  obtain ⟨B,hB,HB⟩ := physicalKS_galilean_rectangle_jets_of_protected_amplitude
  refine ⟨B,hB,?_⟩
  intro φ hφ p s a b u v c d h x₀ r X R θ hab huv hh hr hr₁ htime hX hθ
  dsimp only
  intro h₀ hBuf hRad hAmp hGap hBudget Y hMass
  let M := (r^3)⁻¹
  let K := B/r^4+B/r^6+M^2/2
  let H := physicalKSGalileanHeight φ hφ p s
  have hM : 0 < M := by dsimp [M]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have ha : 0 < a := htime.trans_le (sub_le_self _ (by positivity))
  have hbi : b ∈ Icc a b := ⟨hab,le_rfl⟩
  have hJ (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) (hx : x ∈ Icc u v) :
      |physicalKSGalileanVelocity φ hφ p s t x| ≤ M ∧
      |deriv (physicalKSHeightSlope φ hφ t) (x+p*(t-s))| ≤ B/r^4 ∧
      |iteratedDeriv 3 (physicalKSHeightSlope φ hφ t) (x+p*(t-s))| ≤ B/r^6 := by
    refine ⟨hAmp t ⟨by linarith only [ht.1,pow_nonneg hr.le 4],ht.2⟩ x
      ⟨by linarith only [hx.1,hr.le],by linarith only [hx.2,hr.le]⟩,?_⟩
    have H := HB φ hφ p s hr hr₁ htime hAmp t ht x hx
    exact ⟨by simpa only [iteratedDeriv_one] using H 1 (by decide),
      by simpa only [] using H 3 (by decide)⟩
  obtain ⟨hS,hT⟩ := physicalKS_galilean_height_rectangle_bounds φ hφ p s ha hJ
  have hT₀ (t : ℝ) (ht : t ∈ Icc a b) (y : ℝ) (hy : y ∈ Icc u v) :
      |H t y-H b y| ≤ K*(b-t) := by
    simpa only [abs_sub_comm t b,abs_of_nonneg (sub_nonneg.mpr ht.2)] using hT t ht b hbi y hy
  let K₀ : NNReal := ⟨K,hK⟩
  let M₀ : NNReal := ⟨M,hM.le⟩
  have hTL (y : ℝ) (hy : y ∈ Icc u v) : LipschitzOnWith K₀ (fun t => H t y) (Icc a b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht σ hσ
    rw [Real.dist_eq,Real.dist_eq]
    change |H t y-H σ y| ≤ K*|t-σ|
    exact hT t ht σ hσ y hy
  have hDep (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) (hx : x ∈ Icc c d) :
      X/2 ≤ H t x-twoFootEnvelopeIn (H t) h u v x := by
    have hg := finiteTwoFoot_deep_gap_of_frozen_chord huv hab hh hM hX hS hT₀ h₀ hGap t ht x (hBuf hx)
    have h₁ := mul_le_mul_of_nonneg_left (sub_le_sub_left ht.1 b) (by positivity : 0 ≤ 2*K)
    have h₂ := mul_le_mul_of_nonneg_left (hRad x hx) (by positivity : 0 ≤ 2*M)
    change 2*K*(b-a)+2*M*R ≤ X/2 at hBudget
    linarith only [hg,h₁,h₂,hBudget]
  have hM₀ : 0 < M₀ := hM
  exact finiteDeepColumn_volume_payment hab huv hh hM₀ (half_pos hX) hθ hTL hS hBuf Y hMass hDep


end KS.Stability
