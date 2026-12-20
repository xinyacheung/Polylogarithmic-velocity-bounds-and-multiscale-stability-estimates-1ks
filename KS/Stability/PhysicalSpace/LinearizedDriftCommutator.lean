import KS.Stability.Estimates.HeightWeightUniformTime
import KS.Stability.PhysicalSpace.LinearizedHeightFiniteSlope
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open Set Filter MeasureTheory
open scoped NNReal ENNReal

namespace KS.Stability

/-- The drift commutator with a probability averaging kernel of radius ε.
Both integrability and the whole-line squared L² bound follow from the
probability normalization and translation invariance of volume. -/
theorem real_drift_average_commutator_l2 (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {ε : ℝ} (hν : ∀ᵐ r ∂ν, |r| ≤ ε)
    (U z : ℝ → ℝ) {K : ℝ≥0} (hU : LipschitzWith K U)
    (hz : Measurable z) (hz₂ : Integrable (fun x => (z x)^2) volume) :
    let C := fun x => ∫ r, (U x - U (x-r)) * z (x-r) ∂ν
    Integrable (fun x => (C x)^2) volume ∧
      (∫ x, (C x)^2) ≤ ((K : ℝ) * ε)^2 * ∫ x, (z x)^2 := by
  dsimp only
  let G := fun p : ℝ × ℝ => (z (p.1 - p.2))^2
  let F := fun p : ℝ × ℝ => (U p.1 - U (p.1 - p.2)) * z (p.1 - p.2)
  let A := ((K : ℝ) * ε)^2
  have hGm : Measurable G := (hz.comp (measurable_fst.sub measurable_snd)).pow_const 2
  have hFm : Measurable F :=
    ((hU.continuous.measurable.comp measurable_fst).sub
      (hU.continuous.measurable.comp (measurable_fst.sub measurable_snd))).mul
      (hz.comp (measurable_fst.sub measurable_snd))
  have hg (r : ℝ) : MeasurePreserving (fun x : ℝ => x - r) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-r)
  have he (r : ℝ) : MeasurableEmbedding (fun x : ℝ => x - r) := by
    rw [show (fun x : ℝ => x - r) = (MeasurableEquiv.addRight (-r) : ℝ ≃ᵐ ℝ) from
      funext fun x => sub_eq_add_neg x r]
    exact (MeasurableEquiv.addRight (-r)).measurableEmbedding
  have hGint (r : ℝ) : Integrable (fun x => G (x,r)) volume :=
    (hg r).integrable_comp_of_integrable hz₂
  have hGtrace (r : ℝ) : (∫ x, G (x,r)) = ∫ x, (z x)^2 :=
    (hg r).integral_comp (he r) (fun x => (z x)^2)
  have hG : Integrable G ((volume : Measure ℝ).prod ν) := by
    apply (integrable_prod_iff' hGm.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall hGint, ?_⟩
    have hh : (fun r => ∫ x, ‖G (x,r)‖) = fun _ : ℝ => ∫ x, (z x)^2 := by
      funext r
      refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans (hGtrace r)
      exact Real.norm_of_nonneg (sq_nonneg (z (x-r)))
    rw [hh]
    exact integrable_const _
  have hbound : ∀ᵐ p ∂((volume : Measure ℝ).prod ν), (F p)^2 ≤ A * G p := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hν] with p hp
    have hd := hU.dist_le_mul p.1 (p.1 - p.2)
    rw [Real.dist_eq, Real.dist_eq, sub_sub_cancel] at hd
    have hu : |U p.1 - U (p.1 - p.2)| ≤ (K : ℝ) * ε :=
      hd.trans (mul_le_mul_of_nonneg_left hp K.property)
    have hu₂ : (U p.1 - U (p.1 - p.2))^2 ≤ A := by
      rw [← sq_abs (U p.1 - U (p.1 - p.2))]
      exact pow_le_pow_left₀ (abs_nonneg _) hu 2
    simpa only [F, G, mul_pow] using mul_le_mul_of_nonneg_right hu₂ (sq_nonneg (z (p.1-p.2)))
  have hF : Integrable (fun p => (F p)^2) ((volume : Measure ℝ).prod ν) := by
    apply (hG.const_mul A).mono' (hFm.pow_const 2).aestronglyMeasurable
    filter_upwards [hbound] with p hp
    change ‖(F p)^2‖ ≤ A * G p
    rw [Real.norm_of_nonneg (sq_nonneg (F p))]
    exact hp
  have hJ : ∀ᵐ x : ℝ, (∫ r, F (x,r) ∂ν)^2 ≤ ∫ r, (F (x,r))^2 ∂ν := by
    filter_upwards [hF.prod_right_ae] with x hx
    have hFx : AEStronglyMeasurable (fun r => F (x,r)) ν :=
      (hFm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hLp := (memLp_two_iff_integrable_sq hFx).mpr hx
    have hI : Integrable (fun r => F (x,r)) ν :=
      memLp_one_iff_integrable.mp (hLp.mono_exponent (by norm_num))
    let m := ∫ r, F (x,r) ∂ν
    have hh : (fun r => (F (x,r)-m)^2) =
        fun r => (F (x,r))^2 - (2*m)*F (x,r) + m^2 := by funext r; ring
    have hp : 0 ≤ ∫ r, (F (x,r)-m)^2 ∂ν := integral_nonneg fun _ => sq_nonneg _
    rw [hh] at hp
    have hsub : Integrable (fun r => (F (x,r))^2 - (2*m)*F (x,r)) ν :=
      hx.sub (hI.const_mul (2*m))
    have hadd := integral_add hsub (integrable_const (μ := ν) (m^2))
    have hintegral := integral_sub hx (hI.const_mul (2*m))
    rw [hadd, hintegral, integral_const_mul, integral_const] at hp
    simp only [probReal_univ, one_smul] at hp
    change 0 ≤ (∫ r, (F (x,r))^2 ∂ν) - (2*m)*m + m^2 at hp
    change m^2 ≤ _
    nlinarith only [hp]
  have hM : Integrable (fun x => ∫ r, (F (x,r))^2 ∂ν) volume := hF.integral_prod_left
  have hC : Integrable (fun x => (∫ r, F (x,r) ∂ν)^2) volume := by
    apply hM.mono' (hFm.aestronglyMeasurable.integral_prod_right'.pow 2)
    filter_upwards [hJ] with x hx
    change ‖(∫ r, F (x,r) ∂ν)^2‖ ≤ ∫ r, (F (x,r))^2 ∂ν
    rw [Real.norm_of_nonneg (sq_nonneg (∫ r, F (x,r) ∂ν))]
    exact hx
  refine ⟨hC, ?_⟩
  change (∫ x, (∫ r, F (x,r) ∂ν)^2) ≤ A * ∫ x, (z x)^2
  calc
    _ ≤ ∫ x, ∫ r, (F (x,r))^2 ∂ν := integral_mono_ae hC hM hJ
    _ = ∫ p, (F p)^2 ∂((volume : Measure ℝ).prod ν) := (integral_prod _ hF).symm
    _ ≤ ∫ p, A * G p ∂((volume : Measure ℝ).prod ν) := integral_mono_ae hF (hG.const_mul A) hbound
    _ = _ := by
      rw [integral_const_mul, integral_prod_symm _ hG]
      simp_rw [hGtrace]
      simp

/-- Apply the radius gain to the conservative slope of the actual finite-window
primitive, using its continuous representative on a genuine positive tail. -/
theorem IsPhysicalLinearizedHeight.drift_commutator_at_positive_tail (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T δ : ℝ≥0)
    (hδ : 0 < δ) (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) (r : Set.Icc (δ : ℝ) (T : ℝ))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {ε : ℝ} (hν : ∀ᵐ y ∂ν, |y| ≤ ε) :
    let U := physicalKSHeightSlope φ₀ hφ ((s : ℝ) + (r : ℝ))
    ∃ (K : ℝ≥0) (z : ℝ → ℝ), LipschitzWith K U ∧ Continuous z ∧
      (z =ᵐ[volume] fun x => ((h1D1 (P (includeTimeIntervalFrom δ T r))) x).re) ∧
      let C := fun x => ∫ y, (U x - U (x-y)) * z (x-y) ∂ν
      Integrable (fun x => (C x)^2) volume ∧
        (∫ x, (C x)^2) ≤ ((K : ℝ) * ε)^2 * ∫ x, (z x)^2 := by
  dsimp only
  let U := physicalKSHeightSlope φ₀ hφ ((s : ℝ) + (r : ℝ))
  have hr : 0 < (r : ℝ) := (show 0 < (δ : ℝ) from hδ).trans_le r.property.1
  obtain ⟨K, hU⟩ := physicalKSHeightSlope_lipschitz φ₀ hφ
    (add_pos_of_nonneg_of_pos s.property hr)
  obtain ⟨Z, hZ⟩ := hP.exists_H2_tail φ₀ hφ s T δ hδ P₀ P
  let z := fun x => (h2Representative0 (Z r) x).re
  have hc : Continuous z := Complex.continuous_re.comp (h2Representative0 (Z r)).continuous
  have hz : z =ᵐ[volume] fun x => ((h1D1 (P (includeTimeIntervalFrom δ T r))) x).re := by
    filter_upwards [h2Representative0_ae (Z r)] with x hx
    exact congrArg Complex.re (hx.trans (congrArg (fun q : L2 => q x) (hZ r)))
  have hz₂ : Integrable (fun x => (z x)^2) volume := by
    apply ((Lp.memLp (h2ToL2 (Z r))).norm.integrable_sq).mono'
      (hc.pow 2).aestronglyMeasurable
    filter_upwards [h2Representative0_ae (Z r)] with x hx
    change ‖(z x)^2‖ ≤ ‖(h2ToL2 (Z r)) x‖^2
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (z x)]
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    exact (Complex.abs_re_le_norm _).trans_eq (congrArg norm hx)
  exact ⟨K, z, hU, hc, hz, real_drift_average_commutator_l2 ν hν U z hU hc.measurable hz₂⟩


end KS.Stability
