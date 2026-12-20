import KS.Stability.Localization.CutoffFourierTime
import KS.Stability.Localization.QuarticKernelTail

open MeasureTheory Set Filter
open scoped FourierTransform BigOperators ContDiff

namespace KS.Stability

private theorem fourier_add_pair {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (ξ : ℝ) :
    𝓕 (f+g) ξ = 𝓕 f ξ + 𝓕 g ξ := by
  exact congrFun (VectorFourier.fourierIntegral_add Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf hg) ξ

private theorem fourier_scalar_mul (z : ℂ) (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 (fun y : ℝ => z*f y) ξ = z*𝓕 f ξ := by
  rw [Real.fourier_eq',Real.fourier_eq',←integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  simp only [smul_eq_mul]
  ring

private theorem fourier_finite_sum {ι : Type*} (F : ι → ℝ → ℂ) (S : Finset ι)
    (hF : ∀ i ∈ S, Integrable (F i)) (ξ : ℝ) :
    𝓕 (∑ i ∈ S,F i) ξ = ∑ i ∈ S,𝓕 (F i) ξ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Real.fourier_eq']
  | @insert i S hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      have hI : Integrable (F i) := hF i (Finset.mem_insert_self _ _)
      have hS (j : ι) (hj : j ∈ S) : Integrable (F j) := hF j (Finset.mem_insert_of_mem hj)
      rw [fourier_add_pair hI (integrable_finsetSum' _ hS),ih hS]

/-- Transform the localized real quartic equation, with each source
derivative retained in its true slot. The convolution kernel, rather
than the shell datum, will carry the source derivative. -/
theorem localQuartic_fourier_spatial_operator (ε : ℝ) (f : ℝ → ℂ)
    (G : Fin 4 → ℝ → ℂ) (ξ : ℝ)
    (hf : ContDiff ℝ 4 f) (hfi : ∀ j ≤ 4, Integrable (iteratedDeriv j f))
    (hG : ∀ j : Fin 4, ContDiff ℝ (j.val : ℕ∞ω) (G j))
    (hGi : ∀ (j : Fin 4) (m : ℕ), m ≤ j.val → Integrable (iteratedDeriv m (G j))) :
    𝓕 ((fun x => -iteratedDeriv 4 f x) +
        (fun x => -(ε : ℂ)*iteratedDeriv 2 f x) + ∑ j : Fin 4,iteratedDeriv j.val (G j)) ξ =
      -(((2*Real.pi*ξ)^4-ε*(2*Real.pi*ξ)^2 : ℝ) : ℂ)*𝓕 f ξ +
      ∑ j : Fin 4, ((((2*Real.pi*ξ : ℝ) : ℂ)*Complex.I)^j.val)*𝓕 (G j) ξ := by
  let A := fun x => -iteratedDeriv 4 f x
  let B := fun x => -(ε : ℂ)*iteratedDeriv 2 f x
  let S := fun j : Fin 4 => iteratedDeriv j.val (G j)
  have hA : Integrable A := (hfi 4 (by decide)).neg
  have hB : Integrable B := (hfi 2 (by decide)).const_mul _
  have hS : Integrable (∑ j : Fin 4,S j) :=
    integrable_finsetSum' _ fun j _ => hGi j j.val le_rfl
  change 𝓕 (A+B+∑ j : Fin 4,S j) ξ = _
  rw [fourier_add_pair (hA.add hB) hS,fourier_add_pair hA hB,
    fourier_finite_sum S Finset.univ (fun j _ => hGi j j.val le_rfl)]
  have heA : 𝓕 A ξ = -𝓕 (iteratedDeriv 4 f) ξ := by
    simpa only [A,neg_one_mul] using fourier_scalar_mul (-1) (iteratedDeriv 4 f) ξ
  have heB : 𝓕 B ξ = -(ε : ℂ)*𝓕 (iteratedDeriv 2 f) ξ :=
    fourier_scalar_mul _ _ _
  have hfF (n : ℕ) (hn : n ≤ 4) :
      𝓕 (iteratedDeriv n f) ξ =
        ((((2*Real.pi*ξ : ℝ) : ℂ)*Complex.I)^n)*𝓕 f ξ := by
    have H := congrFun (Real.fourier_iteratedDeriv (N := (4 : ℕ∞)) (n := n) hf
      (fun j hj => hfi j (by exact_mod_cast hj)) (by exact_mod_cast hn)) ξ
    rw [H]
    simp only [smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_ofNat]
    congr 2
    ring
  have hGF (j : Fin 4) : 𝓕 (S j) ξ =
      ((((2*Real.pi*ξ : ℝ) : ℂ)*Complex.I)^j.val)*𝓕 (G j) ξ := by
    have H := congrFun (Real.fourier_iteratedDeriv (N := (j.val : ℕ∞)) (n := j.val) (hG j)
      (fun m hm => hGi j m (by exact_mod_cast hm)) le_rfl) ξ
    change 𝓕 (iteratedDeriv j.val (G j)) ξ = _
    rw [H]
    simp only [smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_ofNat]
    congr 2
    ring
  rw [heA,heB,hfF 4 (by decide),hfF 2 (by decide)]
  simp_rw [hGF]
  simp only [Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_mul,mul_pow,Complex.I_sq,
    show (4 : ℕ) = 2*2 by decide,pow_mul,mul_neg_one]
  ring


end KS.Stability
