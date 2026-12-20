module

public import KS.Regularity.NonlinearSpatial

/-! # Conjugation and real-valued preservation of the actual L¹ endpoints -/

@[expose] public section
noncomputable section
open MeasureTheory FourierTransform Filter
open scoped NNReal ENNReal

namespace KS

def conjugationL1 : L1 →L[ℝ] L1 :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 1 volume

theorem coeFn_conjugationL1 (f : L1) :
    conjugationL1 f =ᵐ[volume] fun x => star (f x) :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLpL f

theorem conjugationL1_apply (f : L1) : conjugationL1 f = star f := by
  apply Lp.ext
  exact (coeFn_conjugationL1 f).trans (Lp.coeFn_star f).symm

theorem continuous_star_L1 : Continuous (fun f : L1 => star f) :=
  conjugationL1.continuous.congr conjugationL1_apply

theorem fourierL1_star (f : L1) (ω : ℝ) :
    fourierL1 (star f) ω = star (fourierL1 f (-ω)) := by
  rw [fourierL1_apply, Real.fourier_congr_ae (Lp.coeFn_star f)]
  exact fourier_conjugate_function (f : ℝ → ℂ) ω

theorem star_derivativeFrequencyMultiplier_neg (η : ℝ) (t : ℝ≥0) (ω : ℝ) :
    star (derivativeFrequencyMultiplier η t (-ω)) = derivativeFrequencyMultiplier η t ω := by
  simp [derivativeFrequencyMultiplier, star_mul,
    star_frequencyMultiplier, frequencyMultiplier_neg, mul_left_comm, mul_comm]

theorem star_eq_of_fourierL1_multiplier (q : ℝ → ℂ)
    (hq : ∀ ω, star (q (-ω)) = q ω) (f : L1) (u v : L2)
    (hu : (fourierL2 u : ℝ → ℂ) =ᵐ[volume] fun ω => q ω * fourierL1 f ω)
    (hv : (fourierL2 v : ℝ → ℂ) =ᵐ[volume] fun ω => q ω * fourierL1 (star f) ω) :
    star u = v := by
  apply fourierL2.injective
  rw [fourierL2_star]
  apply Lp.ext
  filter_upwards [coeFn_conjugateReflectionL2 (fourierL2 u), hv,
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp hu]
    with ω hstar hvω huω
  simp only [Function.comp_apply] at huω
  simp only [hstar, hvω, huω, star_mul, hq, fourierL1_star, mul_comm]

theorem star_endpoint0 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L1) :
    star (endpoint0 η t ht f) = endpoint0 η t ht (star f) :=
  star_eq_of_fourierL1_multiplier (frequencyMultiplier η t)
    (fun ω => (star_frequencyMultiplier η t (-ω)).trans (frequencyMultiplier_neg η t ω))
    f _ _ (coeFn_fourierL2_endpoint0 η t ht f) (coeFn_fourierL2_endpoint0 η t ht (star f))

theorem star_endpoint1 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L1) :
    star (endpoint1 η t ht f) = endpoint1 η t ht (star f) :=
  star_eq_of_fourierL1_multiplier (derivativeFrequencyMultiplier η t)
    (star_derivativeFrequencyMultiplier_neg η t)
    f _ _ (coeFn_fourierL2_endpoint1 η t ht f) (coeFn_fourierL2_endpoint1 η t ht (star f))

theorem star_L1_eq_of_ae_im_eq_zero (f : L1) (hf : ∀ᵐ x : ℝ, (f x).im = 0) :
    star f = f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star f, hf] with x hx him
  exact hx.trans (Complex.conj_eq_iff_im.mpr him)

theorem endpoint0_ae_im_eq_zero (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L1)
    (hf : ∀ᵐ x : ℝ, (f x).im = 0) : ∀ᵐ x : ℝ, (endpoint0 η t ht f x).im = 0 :=
  (star_eq_self_iff_ae_im_eq_zero _).mp ((star_endpoint0 η t ht f).trans
    (congrArg (endpoint0 η t ht) (star_L1_eq_of_ae_im_eq_zero f hf)))

theorem endpoint1_ae_im_eq_zero (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : L1)
    (hf : ∀ᵐ x : ℝ, (f x).im = 0) : ∀ᵐ x : ℝ, (endpoint1 η t ht f x).im = 0 :=
  (star_eq_self_iff_ae_im_eq_zero _).mp ((star_endpoint1 η t ht f).trans
    (congrArg (endpoint1 η t ht) (star_L1_eq_of_ae_im_eq_zero f hf)))

theorem star_productL1 (u v : L2) : star (productL1 u v) = productL1 (star u) (star v) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (productL1 u v), coeFn_productL1 u v,
    coeFn_productL1 (star u) (star v), Lp.coeFn_star u, Lp.coeFn_star v] with x hs hp hsp hu hv
  simp only [hs, Pi.star_apply, hp, hsp, hu, hv, star_mul, mul_comm]

end KS
