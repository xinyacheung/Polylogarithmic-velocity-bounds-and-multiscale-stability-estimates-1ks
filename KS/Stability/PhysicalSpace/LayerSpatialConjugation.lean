import KS.Stability.PhysicalSpace.ConjugationForm

open Set Filter MeasureTheory
open scoped NNReal BigOperators

namespace KS.Stability

private theorem finite_real_lipschitz_sum {κ : Type*} [Fintype κ]
    (K : κ → ℝ≥0) (f : κ → ℝ → ℝ)
    (h : ∀ j, LipschitzWith (K j) (f j)) :
    LipschitzWith (∑ j, K j) (fun x => ∑ j, f j x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, ← Finset.sum_sub_distrib, NNReal.coe_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← dist_eq_norm]
  exact (h j).dist_le_mul x y

/-- The spatial regularity of the one total physical height weight,
with the slope of that total weight retained in the form. -/
theorem physicalKSLayerWeight_spatial {k : ℕ} (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (h θ : Fin k → ℝ)
    (hh : ∀ j, 0 < h j) {t : ℝ} (ht : 0 < t) :
    let b := fun j => physicalKSHeightWeight φ hφ (h j) (θ j) t
    let B := fun x => ∑ j, b j x
    Differentiable ℝ B ∧ (∀ x, deriv B x = ∑ j, deriv (b j) x) ∧
      ∃ K : ℝ≥0, LipschitzWith K (deriv B) := by
  dsimp only
  let b := fun j => physicalKSHeightWeight φ hφ (h j) (θ j) t
  let B := fun x => ∑ j, b j x
  have H (j : Fin k) := physicalKSHeightWeight_first_weak_derivative φ hφ (θ := θ j) (hh j) ht
  choose K hd hLip using H
  have hD (x : ℝ) : HasDerivAt B (∑ j, deriv (b j) x) x :=
    HasDerivAt.fun_sum fun j _ => (hd j x).hasDerivAt
  refine ⟨fun x => (hD x).differentiableAt,fun x => (hD x).deriv,∑ j, K j,?_⟩
  rw [funext fun x => (hD x).deriv]
  exact finite_real_lipschitz_sum K (fun j => deriv (b j)) hLip

/-- The spatial weak form for the joint physical weight. In particular
the quadratic and quartic powers belong to the sum of the slopes. -/
theorem physicalKSLayerWeight_spatial_conjugation {k : ℕ} (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (h θ : Fin k → ℝ)
    (hh : ∀ j, 0 < h j) {t : ℝ} (ht : 0 < t)
    (P : ℝ → ℝ) (hP : ContDiff ℝ 4 P)
    (l r : ℝ) (hl : P l = 0) (hr : P r = 0)
    (hdl : deriv P l = 0) (hdr : deriv P r = 0) :
    let b := fun j => physicalKSHeightWeight φ hφ (h j) (θ j) t
    let B := fun x => ∑ j, b j x
    let Y := fun x => Real.exp (-B x)*P x
    let Q := fun x => Real.exp (-B x)*Y x
    let A := deriv B
    let P₂ := deriv (deriv P)
    let P₄ := deriv (deriv P₂)
    (∫ x in l..r, (-(P₄ x)-P₂ x)*Q x) =
      ∫ x in l..r, -(deriv (deriv Y) x+(A x)^2*Y x)^2 +
        (2*A x*deriv Y x+deriv A x*Y x)^2 + (deriv Y x)^2-(A x*Y x)^2 := by
  obtain ⟨hd,_,K,hA⟩ := physicalKSLayerWeight_spatial φ hφ h θ hh ht
  exact weak_conjugation_spatial_integral (K := K) hd hA hP l r hl hr hdl hdr


end KS.Stability