import KS.Stability.PhysicalSpace.FarClockIntegrable
import KS.Stability.Estimates.ThreeRateIntegral

open Set Filter MeasureTheory
open scoped NNReal BigOperators
namespace KS.Stability

/-- Schur occupation of the actual whole-line flow on a window, conditional
on the integrated localized physical energy balance. All inputs share the
same background clocks. No near-block operator bound is supplied. -/
theorem physical_schur_from_S1 (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (k Q : ℝ) (hk : 1 ≤ k) (hQ₀ : 0 ≤ Q)
    (hM : ∀ r ∈ Icc (s : ℝ) ((s : ℝ)+T), ∀ x, |physicalKSHeightSlope φ hφ r x| ≤ k^3)
    (hQ : ∀ r ∈ Icc (s : ℝ) ((s : ℝ)+T), ∀ x, |deriv (physicalKSHeightSlope φ hφ r) x| ≤ Q*k^4)
    (o W : ℝ) (hW : 0 < W) (hwidth : 2*(53+Q)*k^3*(T : ℝ) ≤ W) (hscale : 1 ≤ k*W)
    (B : ℝ → ℝ) (b : ℤ → ℝ → ℝ) (w v gB gb : ℝ) (hw : 0 < w) (hv : 0 ≤ v)
    (hgB : 0 ≤ gB) (hgb : 0 ≤ gb)
    (hB : IntegrableOn B (Ioc 0 (T : ℝ))) (hb : ∀ i, IntegrableOn (b i) (Ioc 0 (T : ℝ)))
    (hB₀ : 0 ≤ᵐ[volume] B) (hb₀ : ∀ i, 0 ≤ᵐ[volume] b i)
    (HB : (∫ t in Ioc 0 (T : ℝ), B t) ≤ gB) (Hb : ∀ i, (∫ t in Ioc 0 (T : ℝ), b i t) ≤ gb)
    (E : realL2Space → ℝ → ℝ) (datum : realL2Space) :
    let S := fun n : ℤ => Ico (o+(n : ℝ)*W) (o+((n : ℝ)+1)*W)
    let θ := Set.projIcc 0 (T : ℝ) T.property
    let U := windowU φ hφ s T hs
    let Y := fun (f : realL2Space) i z => ‖blockProjection (S i) measurableSet_Ico (U f z)‖
    let q := Real.exp (-1/2)
    let D := 2*Real.exp (1/2)*((1-q)⁻¹+(1-q)⁻¹*q)
    let g := gB+gb
    let N := Real.sqrt (((v+D*g)/w)*Real.exp ((1+3/w)*g))
    let p := Real.exp (-1/4)
    let C := (max N (Real.sqrt 2)/p)*((1-p)⁻¹+(1-p)⁻¹*p)
    (∀ f, ContinuousOn (E f) (Icc 0 (T : ℝ))) →
    (∀ f i (z : TimeInterval T), w*(Y f i z)^2 ≤ E f z.val) →
    (∀ f (z : TimeInterval T), IntegrableOn (fun u => ∑' i, b i u*(Y f i (θ u))^2) (Ioc 0 z.val) ∧
      E f z.val ≤ v*‖f‖^2 + (∫ u in Ioc 0 z.val, B u*E f u) +
        ∫ u in Ioc 0 z.val, ∑' i, b i u*(Y f i (θ u))^2) →
    let m := fun i => ⨆ z, Y datum i z
    Summable (fun i => (m i)^2) ∧ (∑' i, (m i)^2) ≤ C*C*‖datum‖^2 := by
  intro S θ U Y q D g N p C hEc hrec hS
  have hg : 0 ≤ g := add_nonneg hgB hgb
  apply physical_schur_from_near φ hφ s T hs k Q hk hQ₀ hM hQ o W hW hwidth hscale N
    (Real.sqrt_nonneg _) datum
  intro i j _ t f hf
  let c := fun u => (b (j-1) u+b j u+b (j+1) u)/w
  let r := fun u => B u+c u
  have pref (z : TimeInterval T) := (Ioc_subset_Ioc_right z.property.2 : Ioc (0:ℝ) z.val ⊆ Ioc 0 T.val)
  have HBz (z : TimeInterval T) := (setIntegral_mono_set hB (ae_restrict_of_ae hB₀)
    (Filter.Eventually.of_forall (pref z))).trans HB
  have Hbz (z : TimeInterval T) (n : ℤ) := (setIntegral_mono_set (hb n) (ae_restrict_of_ae (hb₀ n))
    (Filter.Eventually.of_forall (pref z))).trans (Hb n)
  have R (z : TimeInterval T) := three_rate_integral (volume.restrict (Ioc 0 z.val)) B b j w gB gb
    hw hgB hgb (hB.mono_set (pref z)) (fun n => (hb n).mono_set (pref z)) (HBz z) (Hbz z)
  have CE (z : TimeInterval T) : ContinuousOn (E f) (uIcc 0 z.val) := by
    rw [uIcc_of_le z.property.1]
    exact (hEc f).mono (Icc_subset_Icc_right z.property.2)
  have hrt : IntervalIntegrable r volume 0 t.val := (intervalIntegrable_iff_integrableOn_Ioc_of_le t.property.1).mpr (R t).1
  apply physical_near_clocks φ hφ s T hs k Q hk hQ₀ hM hQ o W hW hwidth hscale j f t
    (E f) r b w v (1+3/w) g hw hv hg hrt (hrt.mul_continuousOn (CE t)) _ _
    (fun n => (hb n).mono_set (pref t)) hb₀ (fun n => (Hbz t n).trans (le_add_of_nonneg_left hgB)) hf _ i (hrec f i t)
  · filter_upwards [hB₀,hb₀ (j-1),hb₀ j,hb₀ (j+1)] with u h₁ h₂ h₃ h₄
    exact add_nonneg h₁ (div_nonneg (add_nonneg (add_nonneg h₂ h₃) h₄) hw.le)
  · rw [intervalIntegral.integral_of_le t.property.1]
    exact (R t).2
  · intro z hz
    let z' : TimeInterval T := ⟨z,hz.1,hz.2.trans t.property.2⟩
    let μ := volume.restrict (Ioc 0 z)
    have hEz (u : ℝ) (hu : u ∈ Ioc 0 z) : θ u = (⟨u,hu.1.le,hu.2.trans z'.property.2⟩ : TimeInterval T) := by
      exact projIcc_of_mem _ ⟨hu.1.le,hu.2.trans z'.property.2⟩
    have Hrec (n : ℤ) : ∀ᵐ u ∂μ, w*(Y f n (θ u))^2 ≤ E f u := by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := z))] with u hu
      rw [hEz u hu]
      exact hrec f n _
    have Hfar := physical_far_clock_integrable φ hφ s T hs k Q hk hQ₀ hM hQ o W hW hwidth hscale
      j f μ θ continuous_projIcc.measurable b gb (fun n => (hb n).mono_set (pref z'))
      (fun n => ae_restrict_of_ae (hb₀ n)) (Hbz z') hf
    have Bz : IntervalIntegrable B volume 0 z :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hz.1).mpr (hB.mono_set (pref z'))
    have cz : IntervalIntegrable c volume 0 z := by
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hz.1).mpr
      exact ((((hb (j-1)).mono_set (pref z')).add ((hb j).mono_set (pref z'))).add
        ((hb (j+1)).mono_set (pref z'))).div_const w
    rw [intervalIntegral.integral_of_le hz.1]
    exact split_integrated_balance μ j b (fun n u => Y f n (θ u)) B (E f) w v ‖f‖ (E f z)
      hw ((Hrec j).mono (fun u hu => (mul_nonneg hw.le (sq_nonneg _)).trans hu))
      (fun n => ae_restrict_of_ae (hb₀ n)) (fun n _ => Hrec n)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hz.1).mp (Bz.mul_continuousOn (CE z')))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hz.1).mp (cz.mul_continuousOn (CE z')))
      (hS f z').1 Hfar (hS f z').2

end KS.Stability