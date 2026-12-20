import KS.Stability.FiniteIntervals.HLHeightModulus
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Bound the normalized signed cutoff error on the same finite rectangle.
The drop is required only where its actual coefficient is nonzero. -/
theorem finite_HL_ring_error {a b l h temp drop K : ℝ} (ab : a≤b) (lh : l≤h)
    (hp : 0<temp) (k : 0≤K) (F ψ χ J : ℝ → ℝ → ℝ) {m : ℝ} (hm : 0<m)
    (mass : m ≤ ∫ t in a..b,∫ x in l..h,finiteProtectedHLGibbsWeight ψ F χ temp t x)
    (ringCap : ∀ t∈Icc a b,∀ x∈Icc l h,J t x≠0 →
       ψ t x-F t x≤-drop ∧ |J t x|≤K) :
    let A := ∫ t in a..b,∫ x in l..h,finiteProtectedHLGibbsWeight ψ F χ temp t x
    let R := ∫ t in a..b,∫ x in l..h,Real.exp ((ψ t x-F t x)/temp)*J t x
    |R|/A ≤ Real.exp (-drop/temp)*K*(h-l)*(b-a)/m := by
  intro A R
  let c := Real.exp (-drop/temp)*K
  have hc : 0≤c := mul_nonneg (Real.exp_pos _).le k
  have inner (t) (ht : t∈Icc a b) :
      |∫ x in l..h,Real.exp ((ψ t x-F t x)/temp)*J t x|≤c*(h-l) := by
    rw [←abs_of_nonneg (sub_nonneg.mpr lh)]
    rw [←Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    by_cases zero : J t x=0
    · simpa only [zero,mul_zero,norm_zero] using hc
    · rw [uIoc_of_le lh] at hx
      obtain ⟨neg,bnd⟩ := ringCap t ht x (mem_Icc_of_Ioc hx) zero
      rw [Real.norm_eq_abs]
      rw [abs_mul,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right neg hp.le)) bnd
        (abs_nonneg _) (Real.exp_pos _).le
  have outer : |R| ≤ c*(h-l)*(b-a) := by
    rw [←abs_of_nonneg (sub_nonneg.mpr ab)]
    rw [←Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le ab] at ht
    simpa only [Real.norm_eq_abs] using inner t (mem_Icc_of_Ioc ht)
  exact div_le_div₀ ((abs_nonneg R).trans outer) outer hm mass
end KS.Stability


