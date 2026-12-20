module

public import KS.Foundations.H1Characterization
public import KS.Semigroup.H2Evolution
public import KS.Semigroup.RealEvolution

/-! # Reality of the first derivative and the physical H¹ graph under the linear evolution -/

@[expose] public section
noncomputable section
open MeasureTheory SchwartzMap Filter LineDeriv
open scoped NNReal ComplexConjugate

namespace KS

theorem star_fixed_of_fourierL2_derivative (a b : L2) (ha : star a = a)
    (h : fourierL2 b =ᵐ[volume] fun ω =>
      (2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ)) * fourierL2 a ω) :
    star b = b := by
  apply fourierL2.injective
  rw [fourierL2_star]
  apply Lp.ext
  have haF : fourierL2 a =ᵐ[volume] fun ω => star (fourierL2 a (-ω)) := by
    simpa only [← fourierL2_star, ha] using coeFn_conjugateReflectionL2 (fourierL2 a)
  have hreflect := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [coeFn_conjugateReflectionL2 (fourierL2 b), hreflect, h, haF] with ω hb hr hω haω
  simp only [Function.comp_apply] at hr
  have hsymbol : star (2 * (Real.pi : ℂ) * Complex.I * ((-ω : ℝ) : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) := by
    simp only [Complex.star_def, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]
  rw [hb, hr, hω, star_mul, hsymbol, ← haω, mul_comm]

theorem h1D1_star_fixed (U : H1) (hreal : star (h1ToL2 U) = h1ToL2 U) :
    star (h1D1 U) = h1D1 U :=
  star_fixed_of_fourierL2_derivative (h1ToL2 U) (h1D1 U) hreal (coeFn_fourierL2_h1D1 U)

theorem h1D1_ae_im_eq_zero (U : H1) (hreal : star (h1ToL2 U) = h1ToL2 U) :
    ∀ᵐ x : ℝ ∂volume, (h1D1 U x).im = 0 :=
  (star_eq_self_iff_ae_im_eq_zero (h1D1 U)).mp (h1D1_star_fixed U hreal)

theorem distribution_derivative_evolution_h1 (U : H1) (t : ℝ≥0) :
    ∂_{(1 : ℝ)} (evolution 0 t (h1ToL2 U) : 𝓢'(ℝ, ℂ)) =
      (evolution 0 t (h1D1 U) : 𝓢'(ℝ, ℂ)) := by
  let Z : H1 := (BesselPotentialSpace.toLpₗᵢ ℝ ℂ 1 2).symm (evolution 0 t U.toLp)
  have hcoordinate : Z.toLp = evolution 0 t U.toLp := by
    dsimp only [Z]
    rw [← BesselPotentialSpace.toLpₗᵢ_apply, LinearIsometryEquiv.apply_symm_apply]
  have h₀ : h1ToL2 Z = evolution 0 t (h1ToL2 U) := by
    simp only [h1ToL2_apply, hcoordinate, boundedFourierMultiplier_evolution_apply]
  have h₁ : h1D1 Z = evolution 0 t (h1D1 U) := by
    simp only [h1D1_apply, hcoordinate, boundedFourierMultiplier_evolution_apply]
  rw [← h₀, ← h₁]
  exact (h1D1_toDistribution Z).symm

theorem distribution_derivative_evolution_h1_graph (a b : L2)
    (h : ∂_{(1 : ℝ)} (a : 𝓢'(ℝ, ℂ)) = (b : 𝓢'(ℝ, ℂ))) (t : ℝ≥0) :
    ∂_{(1 : ℝ)} (evolution 0 t a : 𝓢'(ℝ, ℂ)) = (evolution 0 t b : 𝓢'(ℝ, ℂ)) := by
  simpa only [h1ToL2_h1GraphLift a b h, h1D1_h1GraphLift a b h] using
    distribution_derivative_evolution_h1 (h1GraphLift (a, b)) t

end KS
