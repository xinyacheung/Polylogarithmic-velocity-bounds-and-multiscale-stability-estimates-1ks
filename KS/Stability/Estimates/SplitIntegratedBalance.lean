import KS.Stability.Estimates.ThreeNearClocks

open Set Filter MeasureTheory
open scoped BigOperators
namespace KS.Stability

/-- Integrate S1 after retaining the three neighboring coefficients in the
Gronwall rate. Far clocks stay attached to their own receiving projections. -/
theorem split_integrated_balance (μ : Measure ℝ) (j : ℤ)
    (b y : ℤ → ℝ → ℝ) (B E : ℝ → ℝ) (w v m e : ℝ) (hw : 0 < w)
    (hE : 0 ≤ᵐ[μ] E) (hb : ∀ i, 0 ≤ᵐ[μ] b i)
    (hy : ∀ i, (i-j).natAbs ≤ 1 → ∀ᵐ t ∂μ, w*(y i t)^2 ≤ E t)
    (hBE : Integrable (fun t => B t*E t) μ)
    (hco : Integrable (fun t => ((b (j-1) t+b j t+b (j+1) t)/w)*E t) μ)
    (hfull : Integrable (fun t => ∑' i, b i t*(y i t)^2) μ)
    (hfar : Integrable (fun t => ∑' i, b i t*(if 2 ≤ (i-j).natAbs then y i t else 0)^2) μ)
    (hS : e ≤ v*m^2 + (∫ t, B t*E t ∂μ) + ∫ t, ∑' i, b i t*(y i t)^2 ∂μ) :
    e ≤ v*m^2 + (∫ t, (B t+(b (j-1) t+b j t+b (j+1) t)/w)*E t ∂μ) +
        ∫ t, ∑' i, b i t*(if 2 ≤ (i-j).natAbs then y i t else 0)^2 ∂μ := by
  let c := fun t => (b (j-1) t+b j t+b (j+1) t)/w*E t
  let F := fun t => ∑' i, b i t*(if 2 ≤ (i-j).natAbs then y i t else 0)^2
  have H := integral_mono_ae hfull (hco.add hfar) (show ∀ᵐ t ∂μ,
      (∑' i, b i t*(y i t)^2) ≤ c t+F t from by
    have hex : ∀ᵐ t ∂μ, ∀ i : ℤ, (i-j).natAbs ≤ 1 → w*(y i t)^2 ≤ E t := by
      apply ae_all_iff.mpr
      intro i
      by_cases h : (i-j).natAbs ≤ 1
      · filter_upwards [hy i h] with t ht using fun _ => ht
      · exact Filter.Eventually.of_forall fun _ h' => (h h').elim
    filter_upwards [ae_all_iff.mpr hb,hex,hE] with t ht hnear hEt
    have H := three_near_clocks j (fun i => b i t) (fun i => y i t) (E t/w)
      ht (div_nonneg hEt hw.le) (fun i hi => (le_div_iff₀ hw).mpr (by simpa only [mul_comm w] using hnear i hi))
    dsimp only [c,F]
    convert H using 1; ring)
  simp only [Pi.add_apply] at H
  rw [integral_add hco hfar] at H
  simp_rw [add_mul]
  rw [integral_add hBE hco]
  linarith only [hS,H]

end KS.Stability
