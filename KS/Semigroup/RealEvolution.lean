module

public import KS.Fourier.SchwartzSymbol
import Mathlib.Tactic.Ring

/-!
# Real-valued preservation of the existing KS evolution

The actual Lp star is lifted by a real-linear continuous map. Spatial conjugation
corresponds under Fourier to frequency reflection followed by conjugation.
The integral identity is used on Schwartz functions and extended by density;
no pointwise Fourier integral formula for an arbitrary L² representative is assumed.
The production multiplier is real and even, so the already constructed evolution
commutes with star and preserves functions that are real-valued almost everywhere.
-/

@[expose] public section
noncomputable section

open MeasureTheory SchwartzMap FourierTransform Filter
open scoped NNReal ENNReal Topology

namespace KS

/-- Complex conjugation on actual L² classes, packaged only as a real-linear map. -/
def conjugationL2 : L2 →L[ℝ] L2 :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 volume

/-- Reflection of the spatial or Fourier variable on real-line L². -/
def reflectionL2 : L2 →ₗᵢ[ℂ] L2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ => -x) (Measure.measurePreserving_neg volume)

/-- Actual pointwise conjugation on Schwartz space is real-linear. -/
def conjugationSchwartz : Schwartz →L[ℝ] Schwartz :=
  SchwartzMap.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)

theorem conjugationSchwartz_apply (φ : Schwartz) (x : ℝ) :
    conjugationSchwartz φ x = star (φ x) := rfl

theorem conjugationSchwartz_coe (φ : Schwartz) :
    (conjugationSchwartz φ : ℝ → ℂ) = fun x => star (φ x) :=
  funext (conjugationSchwartz_apply φ)

theorem coeFn_conjugationL2 (f : L2) :
    conjugationL2 f =ᵐ[volume] fun x => star (f x) :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLpL f

theorem conjugationL2_apply (f : L2) : conjugationL2 f = star f := by
  apply Lp.ext
  exact (coeFn_conjugationL2 f).trans (Lp.coeFn_star f).symm

theorem continuous_star_L2 : Continuous (fun f : L2 => star f) :=
  conjugationL2.continuous.congr conjugationL2_apply

theorem norm_star_L2 (f : L2) : ‖star f‖ = ‖f‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_star f), eLpNorm_star, ← Lp.norm_def]

theorem coeFn_reflectionL2 (f : L2) : reflectionL2 f =ᵐ[volume] fun x => f (-x) :=
  Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_neg volume)

/-- The Fourier-side real-linear operation, with both conjugation and reflection. -/
def conjugateReflectionL2 : L2 →L[ℝ] L2 :=
  (reflectionL2.toContinuousLinearMap.restrictScalars ℝ) ∘L conjugationL2

theorem conjugateReflectionL2_apply (f : L2) :
    conjugateReflectionL2 f = reflectionL2 (star f) :=
  congrArg reflectionL2 (conjugationL2_apply f)

theorem coeFn_conjugateReflectionL2 (f : L2) :
    conjugateReflectionL2 f =ᵐ[volume] fun x => star (f (-x)) :=
  (coeFn_reflectionL2 (conjugationL2 f)).trans
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
      (coeFn_conjugationL2 f))

/-- Being fixed by the actual L² star is exactly being real-valued almost everywhere. -/
theorem star_eq_self_iff_ae_im_eq_zero (f : L2) :
    star f = f ↔ ∀ᵐ x : ℝ, (f x).im = 0 := by
  constructor
  · intro hf
    filter_upwards [Lp.coeFn_star f] with x hx
    exact Complex.conj_eq_iff_im.mp (by simpa only [hf, Pi.star_apply, Complex.star_def] using hx.symm)
  · intro hf
    apply Lp.ext
    filter_upwards [Lp.coeFn_star f, hf] with x hx him
    exact hx.trans (Complex.conj_eq_iff_im.mpr him)

/-- Spatial conjugation is Fourier-side reflection followed by conjugation. -/
theorem fourier_conjugate_function (f : ℝ → ℂ) (ω : ℝ) :
    (𝓕 (fun x => star (f x))) ω = star ((𝓕 f) (-ω)) := by
  simp only [Real.fourier_real_eq_integral_exp_smul, Complex.star_def, smul_eq_mul]
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
    mul_neg, Complex.ofReal_neg, neg_mul, neg_neg]

theorem fourier_conjugationSchwartz (φ : Schwartz) (ω : ℝ) :
    (𝓕 (conjugationSchwartz φ) : Schwartz) ω = star ((𝓕 φ : Schwartz) (-ω)) := by
  simpa only [← conjugationSchwartz_coe, ← SchwartzMap.fourier_coe] using
    fourier_conjugate_function (φ : ℝ → ℂ) ω

theorem conjugationSchwartz_toLp (φ : Schwartz) :
    (conjugationSchwartz φ).toLp 2 volume = star (φ.toLp 2 volume) := by
  apply Lp.ext
  filter_upwards [(conjugationSchwartz φ).coeFn_toLp 2 volume,
    Lp.coeFn_star (φ.toLp 2 volume), φ.coeFn_toLp 2 volume] with x hc hs hφ
  simp only [hc, hs, Pi.star_apply, conjugationSchwartz_apply, hφ]

theorem fourierL2_star_toLp (φ : Schwartz) :
    fourierL2 (star (φ.toLp 2 volume)) = conjugateReflectionL2 (fourierL2 (φ.toLp 2 volume)) := by
  rw [← conjugationSchwartz_toLp]
  apply Lp.ext
  filter_upwards [coeFn_fourierL2_toLp (conjugationSchwartz φ),
    coeFn_conjugateReflectionL2 (fourierL2 (φ.toLp 2 volume)),
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
      (coeFn_fourierL2_toLp φ)] with ω hl hr hφ
  exact hl.trans ((fourier_conjugationSchwartz φ ω).trans ((congrArg star hφ.symm).trans hr.symm))

/-- The actual Fourier isometry intertwines star with conjugate reflection on all L². -/
theorem fourierL2_star (f : L2) :
    fourierL2 (star f) = conjugateReflectionL2 (fourierL2 f) :=
  congrFun
    ((SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) (μ := volume)
      ENNReal.ofNat_ne_top).equalizer
      (fourierL2.continuous.comp continuous_star_L2)
      (conjugateReflectionL2.continuous.comp fourierL2.continuous)
      (funext fourierL2_star_toLp)) f

theorem star_frequencyMultiplier (η : ℝ) (t : ℝ≥0) (ω : ℝ) :
    star (frequencyMultiplier η t ω) = frequencyMultiplier η t ω := by
  simp only [frequencyMultiplier, Complex.star_def, Complex.conj_ofReal]

theorem frequencyMultiplier_neg (η : ℝ) (t : ℝ≥0) (ω : ℝ) :
    frequencyMultiplier η t (-ω) = frequencyMultiplier η t ω := by
  simp [frequencyMultiplier, linearMultiplier, linearSymbol, mul_neg]
  congr 1
  ring

theorem conjugateReflectionL2_multiplication (η : ℝ) (t : ℝ≥0) (f : L2) :
    conjugateReflectionL2 (multiplication η t f) = multiplication η t (conjugateReflectionL2 f) := by
  apply Lp.ext
  filter_upwards [coeFn_conjugateReflectionL2 (multiplication η t f),
    coeFn_multiplication η t (conjugateReflectionL2 f), coeFn_conjugateReflectionL2 f,
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
      (coeFn_multiplication η t f)] with ω hl hr hstar hm
  simp only [Function.comp_apply] at hm
  simp only [hl, hr, hstar, hm, star_mul, star_frequencyMultiplier,
    frequencyMultiplier_neg, mul_comm]

theorem fourierL2_evolution (η : ℝ) (t : ℝ≥0) (f : L2) :
    fourierL2 (evolution η t f) = multiplication η t (fourierL2 f) := by
  simp only [evolution_apply, LinearIsometryEquiv.apply_symm_apply]

/-- The existing complex L² evolution commutes with actual pointwise conjugation. -/
theorem star_evolution (η : ℝ) (t : ℝ≥0) (f : L2) :
    star (evolution η t f) = evolution η t (star f) := by
  apply fourierL2.injective
  simp only [fourierL2_star, fourierL2_evolution, conjugateReflectionL2_multiplication]

theorem evolution_star_fixed (η : ℝ) (t : ℝ≥0) (f : L2) (hf : star f = f) :
    star (evolution η t f) = evolution η t f :=
  (star_evolution η t f).trans (congrArg (evolution η t) hf)

theorem evolution_ae_im_eq_zero (η : ℝ) (t : ℝ≥0) (f : L2)
    (hf : ∀ᵐ x : ℝ, (f x).im = 0) :
    ∀ᵐ x : ℝ, (evolution η t f x).im = 0 :=
  (star_eq_self_iff_ae_im_eq_zero (evolution η t f)).mp
    (evolution_star_fixed η t f ((star_eq_self_iff_ae_im_eq_zero f).mpr hf))

end KS
