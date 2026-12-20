import KS.Stability.PhysicalSpace.SchurNear
import KS.Stability.Estimates.WindowCost

open Set Filter MeasureTheory
open scoped NNReal BigOperators
namespace KS.Stability

/-- Integrate all far receiving clocks on the actual sharp-block evolution.
The measure may be restricted to any prefix. -/
theorem physical_far_clocks (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (k Q : ℝ) (hk : 1 ≤ k) (hQ₀ : 0 ≤ Q)
    (hM : ∀ r ∈ Icc (s : ℝ) ((s : ℝ)+T), ∀ x, |physicalKSHeightSlope φ hφ r x| ≤ k^3)
    (hQ : ∀ r ∈ Icc (s : ℝ) ((s : ℝ)+T), ∀ x, |deriv (physicalKSHeightSlope φ hφ r) x| ≤ Q*k^4)
    (o W : ℝ) (hW : 0 < W) (hwidth : 2*(53+Q)*k^3*(T : ℝ) ≤ W) (hscale : 1 ≤ k*W)
    (j : ℤ) (f : realL2Space) (μ : Measure ℝ) (θ : ℝ → TimeInterval T)
    (hθ : Measurable θ) (b : ℤ → ℝ → ℝ) (g : ℝ)
    (hb : ∀ i, Integrable (b i) μ) (hb₀ : ∀ i, 0 ≤ᵐ[μ] b i)
    (hg : ∀ i, (∫ t, b i t ∂μ) ≤ g) :
    let S := fun n : ℤ => Ico (o+(n : ℝ)*W) (o+((n : ℝ)+1)*W)
    let U := windowU φ hφ s T hs
    let q := Real.exp (-1/2)
    (∀ᵐ x ∂volume, x ∉ S j → f.val x = 0) →
    (∫ t, ∑' i : ℤ, b i t * (if 2 ≤ (i-j).natAbs then
      ‖blockProjection (S i) measurableSet_Ico (U f (θ t))‖ else 0)^2 ∂μ)
      ≤ g*((2*Real.exp (1/2)*‖f‖^2)*((1-q)⁻¹+(1-q)⁻¹*q)) := by
  intro S U q hf
  let A := 2*Real.exp (1/2)*‖f‖^2
  have ha : 0 ≤ A := by dsimp [A]; positivity
  have hq : 0 < q := Real.exp_pos _
  have hn := hasSum_geometric_of_lt_one hq.le (show q < 1 from Real.exp_lt_one_iff.mpr (by norm_num))
  have hz : HasSum (fun n : ℤ => q^n.natAbs) ((1-q)⁻¹+(1-q)⁻¹*q) := by
    apply HasSum.of_nat_of_neg_add_one
    · simpa using hn
    · change HasSum (fun n : ℕ => q^(n+1)) _
      simpa only [pow_succ] using hn.mul_right q
  have hh : HasSum (fun i : ℤ => A*q^(i-j).natAbs) _ :=
    ((Equiv.subRight j).hasSum_iff.mpr hz).mul_left A
  rw [← hh.tsum_eq]
  apply block_clock_cost μ b _ _ g hb hb₀ hg
  · intro i
    split_ifs
    · exact (((blockProjection (S i) measurableSet_Ico).continuous.comp
        (U f).continuous).norm.measurable.comp hθ).aestronglyMeasurable
    · exact aestronglyMeasurable_const
  · intro i
    apply Filter.Eventually.of_forall
    intro t
    split_ifs with h
    · have H := davies_far_window φ hφ s T hs k Q hk hQ₀ hM hQ o W hW hwidth i j h (θ t) f hf
      have hN : (2 : ℝ) ≤ (i-j).natAbs := by exact_mod_cast h
      have he := mul_le_mul_of_nonneg_right hscale (show 0 ≤ ((i-j).natAbs : ℝ)-1 by linarith)
      have HS := pow_le_pow_left₀ (norm_nonneg _) H 2
      apply HS.trans
      rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sq,← Real.exp_add]
      dsimp only [A,q]
      rw [← Real.exp_nat_mul]
      have hh := Real.exp_le_exp.mpr (show -(k*W)*(((i-j).natAbs : ℝ)-1)/4 +
          -(k*W)*(((i-j).natAbs : ℝ)-1)/4 ≤ 1/2+((i-j).natAbs : ℝ)*(-1/2) by linarith only [he])
      rw [Real.exp_add (1/2)] at hh
      nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg ‖f‖)]
    · simpa using mul_nonneg ha (pow_nonneg hq.le (i-j).natAbs)
  · exact fun i => mul_nonneg ha (pow_nonneg hq.le _)
  · exact hh.summable

end KS.Stability