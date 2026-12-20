import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Set Filter
open scoped Topology
namespace KS.Stability

/-- Convert the real first-crossing exclusion to the final uniform
polylog estimate. The cutoff and prefactor precede both M and T. -/
theorem actual_polylog_from_first_crossing (m : ℝ) :
    ∃ C : ℝ,1≤C ∧ ∀ M T : ℝ,1≤M → 0≤T →
      (m≤M → M^(1/32:ℝ)<Real.log (2+M*T)) →
      M≤C*(1+Real.log (2+T))^32 := by
  have limit := isLittleO_log_rpow_atTop (show (0:ℝ)<1/32 by norm_num)
  have cut : ∀ᶠ X : ℝ in atTop,Real.log X≤(1/4:ℝ)*X^(1/32:ℝ) := by
    filter_upwards [limit.def (show (0:ℝ)<1/4 by norm_num),eventually_ge_atTop (1:ℝ)] with X h h1
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg h1),Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans h1) _)] at h
    exact h
  obtain ⟨N,Np⟩ := eventually_atTop.1 cut
  let m₀ := max 2 (max m N)
  let C := max m₀ (2^32:ℝ)
  have m₂ : 2≤m₀ := le_max_left ..
  have m1 : 1≤m₀ := by linarith only [m₂]
  have c1 : 1≤C := m1.trans (le_max_left ..)
  refine ⟨C,c1,?_⟩
  intro M T M1 T0 exclusive
  have ht : 1≤1+Real.log (2+T) := by linarith only [Real.log_nonneg (show 1≤2+T by linarith)]
  by_cases h : M<m₀
  · have c : M≤C := h.le.trans (le_max_left ..)
    exact c.trans (le_mul_of_one_le_right (zero_le_one.trans c1) (one_le_pow₀ ht))
  have ge₀ : m₀≤M := le_of_not_gt h
  have geM : 2≤M := m₂.trans ge₀
  have geN : N≤2+M := by linarith only [ge₀,(le_max_right m N).trans (le_max_right 2 _)]
  have gm : m≤M := ((le_max_left m N).trans (le_max_right 2 _)).trans ge₀
  have log := exclusive gm
  have bound : Real.log (2+M*T)≤Real.log (2+T)+Real.log (2+M) := by
    rw [←Real.log_mul (by linarith) (by linarith)]
    apply Real.log_le_log (by positivity)
    nlinarith only [T0,M1]
  have sub := Np (2+M) geN
  have price : (2+M)^(1/32:ℝ)≤2*M^(1/32:ℝ) := by
    calc
      _ ≤ (2*M)^(1/32:ℝ) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by positivity : 0≤M)]
        have two : (2 : ℝ)^(1/32:ℝ)≤2 := by
          simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le
            (by norm_num : (1:ℝ)≤2) (by norm_num : (1/32:ℝ)≤1))
        exact mul_le_mul_of_nonneg_right two (Real.rpow_nonneg (by positivity) _)
  have strong : M^(1/32:ℝ)≤2*(1+Real.log (2+T)) := by
    linarith only [log,bound,sub,mul_le_mul_of_nonneg_left price (by norm_num : 0≤(1/4:ℝ))]
  have P := pow_le_pow_left₀ (Real.rpow_nonneg (zero_le_one.trans M1) _) strong 32
  rw [←Real.rpow_natCast,←Real.rpow_mul (zero_le_one.trans M1),mul_pow] at P
  norm_num [Real.rpow_one] at P
  have hC : (4294967296 : ℝ)≤C := by
    dsimp only [C]
    exact ((show (4294967296 : ℝ)=2^32 by norm_num).le).trans (le_max_right m₀ (2^32:ℝ))
  exact P.trans (mul_le_mul_of_nonneg_right hC (pow_nonneg (zero_le_one.trans ht) _))

end KS.Stability
