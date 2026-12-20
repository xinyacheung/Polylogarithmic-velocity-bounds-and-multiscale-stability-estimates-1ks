import KS.Stability.Estimates.GapSpatialPartition

open MeasureTheory Filter
open scoped NNReal Topology

namespace KS.Stability

/-- The actual weight for the weak conjugation. -/
noncomputable def physicalKSHeightWeight (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (h θ t x : ℝ) : ℝ :=
  (θ / 2) * (physicalKSHeight φ₀ hφ t x - twoFootEnvelope (physicalKSHeight φ₀ hφ t) h x)

theorem physicalKSHeightWeight_first_weak_derivative (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {h θ t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    let b := physicalKSHeightWeight φ₀ hφ h θ t
    ∃ B : ℝ≥0, Differentiable ℝ b ∧ LipschitzWith B (deriv b) := by
  dsimp only
  let H := physicalKSHeight φ₀ hφ t
  let Δ := fun y => H y - twoFootEnvelope H h y
  let b := physicalKSHeightWeight φ₀ hφ h θ t
  obtain ⟨L, _, hL⟩ := physicalKSHeight_space_lipschitz_on φ₀ hφ ht (le_refl t)
  have hc := twoFootEnvelope_differentiable hh (hL t ⟨le_rfl, le_rfl⟩)
    (fun x => (physicalKSHeight_derivative_laws φ₀ hφ ht x).1)
  have hD (x : ℝ) : HasDerivAt Δ (physicalKSHeightSlope φ₀ hφ t x -
      deriv (twoFootEnvelope H h) x) x :=
    ((physicalKSHeight_derivative_laws φ₀ hφ ht x).1).fun_sub (hc x).hasDerivAt
  have hb (x : ℝ) : HasDerivAt b ((θ / 2) * deriv Δ x) x :=
    (((hD x).differentiableAt.hasDerivAt).const_mul (θ / 2))
  obtain ⟨K, hK, _, _⟩ := physicalKSHeight_gap_weak_spatial φ₀ hφ hh ht
  have hEq : deriv b = fun x => (θ / 2) * deriv Δ x := funext fun x => (hb x).deriv
  let B : ℝ≥0 := ⟨|θ / 2| * (K : ℝ), mul_nonneg (abs_nonneg _) K.property⟩
  refine ⟨B, fun x => (hb x).differentiableAt, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [hEq, Real.dist_eq, Real.dist_eq]
  change |(θ / 2) * deriv Δ x - (θ / 2) * deriv Δ y| ≤ (|θ / 2| * (K : ℝ)) * |x - y|
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using hK.dist_le_mul x y)
    (abs_nonneg _)

/-- First spatial derivative of a signed weight times a test. -/
theorem derivative_exp_weight_mul {b Y : ℝ → ℝ} {x s A dY : ℝ}
    (hb : HasDerivAt b A x) (hY : HasDerivAt Y dY x) :
    HasDerivAt (fun y => Real.exp (s * b y) * Y y)
      (Real.exp (s * b x) * (dY + s * A * Y x)) x := by
  have hE := (Real.hasDerivAt_exp (s * b x)).comp x (hb.const_mul s)
  apply (hE.fun_mul hY).congr_deriv
  dsimp only [Function.comp_apply]
  ring

/-- Second derivative using only a derivative of the first weight slope at the evaluation point. -/
theorem derivative2_exp_weight_mul {b Y : ℝ → ℝ} (s x : ℝ)
    (hb : Differentiable ℝ b) (hY : Differentiable ℝ Y)
    (hA : DifferentiableAt ℝ (deriv b) x) (hDY : DifferentiableAt ℝ (deriv Y) x) :
    let A := deriv b
    let A₁ := deriv A
    HasDerivAt (deriv (fun y => Real.exp (s * b y) * Y y))
      (Real.exp (s * b x) *
        (deriv (deriv Y) x + s ^ 2 * A x ^ 2 * Y x +
          s * (2 * A x * deriv Y x + A₁ x * Y x))) x := by
  dsimp only
  let A := deriv b
  let W := fun y => Real.exp (s * b y) * Y y
  have hW : deriv W = fun y => Real.exp (s * b y) * (deriv Y y + s * A y * Y y) :=
    funext fun y => (derivative_exp_weight_mul (s := s) (hb y).hasDerivAt (hY y).hasDerivAt).deriv
  change HasDerivAt (deriv W) _ x
  rw [hW]
  have hE := (Real.hasDerivAt_exp (s * b x)).comp x ((hb x).hasDerivAt.const_mul s)
  have hterm := hDY.hasDerivAt.fun_add ((hA.hasDerivAt.const_mul s).fun_mul (hY x).hasDerivAt)
  apply (hE.fun_mul hterm).congr_deriv
  dsimp only [Function.comp_apply]
  ring

/-- Exact real weak quadratic expression from the two second-order derivative products in H1. -/
theorem weak_conjugation_spatial_ae {b Y : ℝ → ℝ} {B : ℝ≥0}
    (hb : Differentiable ℝ b) (hA : LipschitzWith B (deriv b))
    (hY : Differentiable ℝ Y) (hDY : ∀ᵐ x : ℝ, DifferentiableAt ℝ (deriv Y) x) :
    let A := deriv b
    let A₁ := deriv A
    let P := fun x => Real.exp (b x) * Y x
    let Q := fun x => Real.exp (-b x) * Y x
    ∀ᵐ x : ℝ,
      -(deriv (deriv P) x * deriv (deriv Q) x) + deriv P x * deriv Q x =
        -((deriv (deriv Y) x + A x ^ 2 * Y x) ^ 2) +
          (2 * A x * deriv Y x + A₁ x * Y x) ^ 2 + deriv Y x ^ 2 - (A x * Y x) ^ 2 := by
  dsimp only
  filter_upwards [hA.ae_differentiableAt_real, hDY] with x hx hy
  have hP := (derivative2_exp_weight_mul 1 x hb hY hx hy).deriv
  have hQ := (derivative2_exp_weight_mul (-1) x hb hY hx hy).deriv
  have hp := (derivative_exp_weight_mul (s := 1) (hb x).hasDerivAt (hY x).hasDerivAt).deriv
  have hq := (derivative_exp_weight_mul (s := -1) (hb x).hasDerivAt (hY x).hasDerivAt).deriv
  simp only [one_mul, neg_one_mul, one_pow, neg_sq] at hP hQ hp hq
  rw [hP, hQ, hp, hq]
  have hE : Real.exp (b x) * Real.exp (-b x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  let S := deriv (deriv Y) x + (deriv b x) ^ 2 * Y x
  let T := 2 * deriv b x * deriv Y x + deriv (deriv b) x * Y x
  change _ = -(S ^ 2) + T ^ 2 + deriv Y x ^ 2 - (deriv b x * Y x) ^ 2
  calc
    _ = (Real.exp (b x) * Real.exp (-b x)) *
        (-(S + T) * (S - T) + (deriv Y x + deriv b x * Y x) * (deriv Y x - deriv b x * Y x)) := by
      dsimp [S, T]; ring
    _ = _ := by rw [hE]; ring

end KS.Stability
