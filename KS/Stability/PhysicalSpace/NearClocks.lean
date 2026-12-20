import KS.Stability.PhysicalSpace.FarClocks
import KS.Stability.Estimates.NearEnergy

open Set Filter MeasureTheory
open scoped NNReal BigOperators
namespace KS.Stability

/-- Single-block occupation from the split localized balance. The far source
is the actual physical projection. Its time integral is proved here. -/
theorem physical_near_clocks (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (k Q : ℝ) (hk : 1 ≤ k) (hQ₀ : 0 ≤ Q)
    (hM : ∀ r ∈ Icc (s : ℝ) ((s : ℝ)+T), ∀ x, |physicalKSHeightSlope φ hφ r x| ≤ k^3)
    (hQ : ∀ r ∈ Icc (s : ℝ) ((s : ℝ)+T), ∀ x, |deriv (physicalKSHeightSlope φ hφ r) x| ≤ Q*k^4)
    (o W : ℝ) (hW : 0 < W) (hwidth : 2*(53+Q)*k^3*(T : ℝ) ≤ W) (hscale : 1 ≤ k*W)
    (j : ℤ) (f : realL2Space) (t : TimeInterval T) (E r : ℝ → ℝ)
    (b : ℤ → ℝ → ℝ) (w v L g : ℝ) (hw : 0 < w) (hv : 0 ≤ v) (hg : 0 ≤ g)
    (hr : IntervalIntegrable r volume 0 t.val)
    (hp : IntervalIntegrable (fun u => r u*E u) volume 0 t.val)
    (hr₀ : ∀ᵐ u : ℝ, 0 ≤ r u)
    (hclock : (∫ u in (0:ℝ)..t.val, r u) ≤ L*g)
    (hb : ∀ i, IntegrableOn (b i) (Ioc 0 t.val))
    (hb₀ : ∀ i, 0 ≤ᵐ[volume] b i)
    (hbg : ∀ i, (∫ u in Ioc 0 t.val, b i u) ≤ g) :
    let S := fun n : ℤ => Ico (o+(n : ℝ)*W) (o+((n : ℝ)+1)*W)
    let θ := Set.projIcc 0 (T : ℝ) T.property
    let U := windowU φ hφ s T hs
    let Y := fun i z => ‖blockProjection (S i) measurableSet_Ico (U f z)‖
    let q := Real.exp (-1/2)
    let D := 2*Real.exp (1/2)*((1-q)⁻¹+(1-q)⁻¹*q)
    (∀ᵐ x ∂volume, x ∉ S j → f.val x = 0) →
    (∀ z ∈ Icc 0 t.val, E z ≤ v*‖f‖^2 + (∫ u in (0:ℝ)..z, r u*E u) +
       ∫ u in Ioc 0 z, ∑' i : ℤ, b i u*(if 2 ≤ (i-j).natAbs then Y i (θ u) else 0)^2) →
    ∀ i, w*(Y i t)^2 ≤ E t.val →
      Y i t ≤ Real.sqrt (((v+D*g)/w)*Real.exp (L*g))*‖f‖ := by
  intro S θ U Y q D hf hbalance i hrec
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  apply near_from_split_energy E r t.property.1 w v D L g ‖f‖ (Y i t) hw
    (norm_nonneg _) (norm_nonneg _) (add_nonneg hv (mul_nonneg hD hg)) hr hp hr₀ hclock _ hrec
  intro z hz
  have sub : Ioc (0:ℝ) z ⊆ Ioc 0 t.val := Ioc_subset_Ioc_right hz.2
  have H := physical_far_clocks φ hφ s T hs k Q hk hQ₀ hM hQ o W hW hwidth hscale j f
    (volume.restrict (Ioc 0 z)) θ continuous_projIcc.measurable b g
    (fun n => (hb n).mono_set sub) (fun n => ae_restrict_of_ae (hb₀ n))
    (fun n => (setIntegral_mono_set (hb n) (ae_restrict_of_ae (hb₀ n)) (Filter.Eventually.of_forall sub)).trans (hbg n)) hf
  have HS := (hbalance z hz).trans (add_le_add_right H _)
  dsimp only [D,q]
  linarith only [HS]

end KS.Stability