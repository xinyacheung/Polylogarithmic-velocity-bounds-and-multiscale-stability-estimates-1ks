module

public import KS.Semigroup.L2Semigroup
import Mathlib.Tactic.Ring

/-!
# The KS spatial differential expression on Schwartz functions

All derivatives are Mathlib's actual derivatives. Their Fourier transforms
identify the spatial expression `-η φ - φ'' - φ''''` with the negative of
the production `linearSymbol`, at angular frequency `2π ω`.
Schwartz closure proves the polynomial Fourier product belongs to L², and
the final equalities use the already constructed `fourierL2`.
This module proves no time derivative or semigroup generator-domain theorem.
-/

@[expose] public section
noncomputable section

open MeasureTheory SchwartzMap FourierTransform Filter
open scoped NNReal ENNReal

namespace KS

/-- Actual complex Schwartz functions on the real line. -/
abbrev Schwartz : Type := 𝓢(ℝ, ℂ)

/-- Iteration of Mathlib's actual one-dimensional Schwartz derivative. -/
def schwartzDerivative : ℕ → Schwartz → Schwartz
  | 0, φ => φ
  | n + 1, φ => SchwartzMap.derivCLM ℂ ℂ (schwartzDerivative n φ)

theorem schwartzDerivative_coe (n : ℕ) (φ : Schwartz) :
    (schwartzDerivative n φ : ℝ → ℂ) = iteratedDeriv n (φ : ℝ → ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    simp only [schwartzDerivative, SchwartzMap.derivCLM_apply, iteratedDeriv_succ, ih]

theorem integrable_schwartz_iteratedDeriv (n : ℕ) (φ : Schwartz) :
    Integrable (iteratedDeriv n (φ : ℝ → ℂ)) volume := by
  simpa only [← schwartzDerivative_coe n φ] using (schwartzDerivative n φ).integrable

theorem fourier_schwartzDerivative (n : ℕ) (φ : Schwartz) (ω : ℝ) :
    (𝓕 (schwartzDerivative n φ) : Schwartz) ω =
      (2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ)) ^ n * (𝓕 φ : Schwartz) ω := by
  simpa only [← schwartzDerivative_coe n φ, ← SchwartzMap.fourier_coe, smul_eq_mul] using
    congrFun (Real.fourier_iteratedDeriv (N := ⊤) (n := n) (φ.smooth ⊤)
      (fun k _ => integrable_schwartz_iteratedDeriv k φ) le_top) ω

/-- The KS spatial differential expression on Schwartz functions, not a generator-domain claim. -/
def schwartzLinear (η : ℝ) (φ : Schwartz) : Schwartz :=
  (-(η : ℂ)) • φ - schwartzDerivative 2 φ - schwartzDerivative 4 φ

theorem schwartzLinear_apply (η : ℝ) (φ : Schwartz) (x : ℝ) :
    schwartzLinear η φ x = -(η : ℂ) * φ x -
      iteratedDeriv 2 (φ : ℝ → ℂ) x - iteratedDeriv 4 (φ : ℝ → ℂ) x := by
  simp only [schwartzLinear, sub_apply, smul_apply, smul_eq_mul,
    ← schwartzDerivative_coe]

theorem fourier_schwartzLinear (η : ℝ) (φ : Schwartz) (ω : ℝ) :
    (𝓕 (schwartzLinear η φ) : Schwartz) ω =
      -(linearSymbol η (2 * Real.pi * ω) : ℂ) * (𝓕 φ : Schwartz) ω := by
  change ((fourierCLM ℂ Schwartz)
    (-(η : ℂ) • φ - schwartzDerivative 2 φ - schwartzDerivative 4 φ)) ω = _
  simp only [map_sub, map_smul, fourierCLM_apply, sub_apply, smul_apply,
    smul_eq_mul, fourier_schwartzDerivative]
  simp only [linearSymbol, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_ofNat, mul_pow, Complex.I_sq]
  rw [show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 from pow_mul _ 2 2, Complex.I_sq]
  ring

theorem schwartzSymbol_memLp (η : ℝ) (φ : Schwartz) :
    MemLp (fun ω : ℝ => -(linearSymbol η (2 * Real.pi * ω) : ℂ) *
      (𝓕 φ : Schwartz) ω) 2 volume :=
  ((𝓕 (schwartzLinear η φ) : Schwartz).memLp 2 volume).ae_eq
    (Eventually.of_forall (fourier_schwartzLinear η φ))

/-- The polynomial Fourier expression as a genuine L² class, with its membership proved. -/
def schwartzSymbolL2 (η : ℝ) (φ : Schwartz) : L2 :=
  (schwartzSymbol_memLp η φ).toLp
    (fun ω => -(linearSymbol η (2 * Real.pi * ω) : ℂ) * (𝓕 φ : Schwartz) ω)

theorem fourierL2_toLp (φ : Schwartz) :
    fourierL2 (φ.toLp 2 volume) = (𝓕 φ : Schwartz).toLp 2 volume :=
  SchwartzMap.toLp_fourier_eq φ

theorem coeFn_fourierL2_toLp (φ : Schwartz) :
    fourierL2 (φ.toLp 2 volume) =ᵐ[volume] (𝓕 φ : Schwartz) := by
  simpa only [fourierL2_toLp] using (𝓕 φ : Schwartz).coeFn_toLp 2 volume

theorem fourierL2_schwartzLinear (η : ℝ) (φ : Schwartz) :
    fourierL2 ((schwartzLinear η φ).toLp 2 volume) = schwartzSymbolL2 η φ := by
  rw [fourierL2_toLp]
  exact MemLp.toLp_congr _ _ (Eventually.of_forall (fourier_schwartzLinear η φ))

theorem coeFn_fourierL2_schwartzLinear (η : ℝ) (φ : Schwartz) :
    fourierL2 ((schwartzLinear η φ).toLp 2 volume) =ᵐ[volume]
      fun ω => -(linearSymbol η (2 * Real.pi * ω) : ℂ) * fourierL2 (φ.toLp 2 volume) ω := by
  apply (coeFn_fourierL2_toLp (schwartzLinear η φ)).trans
  filter_upwards [coeFn_fourierL2_toLp φ] with ω hω
  simp only [fourier_schwartzLinear, hω]

theorem schwartzSymbol_fourierL2_memLp (η : ℝ) (φ : Schwartz) :
    MemLp (fun ω : ℝ => -(linearSymbol η (2 * Real.pi * ω) : ℂ) *
      fourierL2 (φ.toLp 2 volume) ω) 2 volume :=
  (Lp.memLp (fourierL2 ((schwartzLinear η φ).toLp 2 volume))).ae_eq
    (coeFn_fourierL2_schwartzLinear η φ)

/-- The production multiplier uses exactly the symbol identified by the spatial calculation. -/
theorem frequencyMultiplier_eq_exp_symbol (η : ℝ) (t : ℝ≥0) (ω : ℝ) :
    frequencyMultiplier η t ω =
      (Real.exp (-(t : ℝ) * linearSymbol η (2 * Real.pi * ω)) : ℂ) := rfl

end KS
