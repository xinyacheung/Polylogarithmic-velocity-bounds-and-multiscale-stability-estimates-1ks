import Mathlib.MeasureTheory.Integral.DominatedConvergence
import KS.Stability.Estimates.AccumulatedRateGronwall

open MeasureTheory Set Filter
open scoped BigOperators
namespace KS.Stability

/-- Charge the clock of each receiving block to its own peak mass. The
hypotheses bound the supremum of integrals, not the integral of the supremum. -/
theorem block_clock_cost {ι τ : Type*} [Countable ι] [MeasurableSpace τ]
    (μ : Measure τ) (b y : ι → τ → ℝ) (M : ι → ℝ) (g : ℝ)
    (hb : ∀ i, Integrable (b i) μ) (hb₀ : ∀ i, 0 ≤ᵐ[μ] b i)
    (hg : ∀ i, (∫ t, b i t ∂μ) ≤ g) (hy : ∀ i, AEStronglyMeasurable (y i) μ)
    (hyM : ∀ i, ∀ᵐ t ∂μ, (y i t)^2 ≤ M i) (hM : ∀ i, 0 ≤ M i)
    (hMs : Summable M) :
    (∫ t, ∑' i, b i t*(y i t)^2 ∂μ) ≤ g*(∑' i, M i) := by
  let f := fun i t => b i t*(y i t)^2
  have H (i : ι) : ∀ᵐ t ∂μ, ‖f i t‖ ≤ b i t*M i := by
    filter_upwards [hb₀ i,hyM i] with t h₀ h₁
    rw [Real.norm_of_nonneg (mul_nonneg h₀ (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left h₁ h₀
  have hi (i : ι) : Integrable (f i) μ := ((hb i).mul_const (M i)).mono'
    ((hb i).aestronglyMeasurable.mul ((hy i).pow 2)) (H i)
  have hc (i : ι) : (∫ t, ‖f i t‖ ∂μ) ≤ g*M i := by
    have H' := integral_mono_ae (hi i).norm ((hb i).mul_const (M i)) (H i)
    rw [integral_mul_const] at H'
    exact H'.trans (mul_le_mul_of_nonneg_right (hg i) (hM i))
  have hs : Summable (fun i => ∫ t, ‖f i t‖ ∂μ) :=
    (hMs.mul_left g).of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hc
  change (∫ t, ∑' i, f i t ∂μ) ≤ _
  rw [← integral_tsum_of_summable_integral_norm hi hs,← tsum_mul_left]
  apply Summable.tsum_le_tsum _ (hasSum_integral_of_summable_integral_norm hi hs).summable (hMs.mul_left g)
  intro i
  exact ((le_abs_self _).trans (norm_integral_le_integral_norm (f i))).trans (hc i)

/-- A zero-cost window has unit gain. All short windows are concatenated on
the same physical energy, without multiplying a Schur constant at each step. -/
theorem window_gain_product (E g : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hE : ∀ n, 0 ≤ E n) (hg : ∀ n, 0 ≤ g n)
    (hstep : ∀ n, E (n+1)-E n ≤ K*g n*Real.exp (K*g n)*E n) (n : ℕ) :
    E n ≤ E 0*Real.exp (2*K*(∑ j ∈ Finset.range n, g j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let z := K*g n
    have hz : 0 ≤ z := mul_nonneg hK (hg n)
    have h₁ : 1+z*Real.exp z ≤ Real.exp (z+z) := by
      rw [Real.exp_add]
      have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp z) (Real.exp_nonneg z)
      have h' := Real.one_le_exp hz
      linarith
    have he := mul_le_mul_of_nonneg_left h₁ (hE n)
    rw [Finset.sum_range_succ,mul_add,Real.exp_add,← mul_assoc]
    have he' : Real.exp (2*K*g n) = Real.exp (z+z) := by congr 1; dsimp only [z]; ring
    rw [he']
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (Real.exp_nonneg _))
    change E (n+1) ≤ E n*Real.exp (z+z)
    change E n*(1+K*g n*Real.exp (K*g n)) ≤ _ at he
    linarith only [hstep n,he]

end KS.Stability
