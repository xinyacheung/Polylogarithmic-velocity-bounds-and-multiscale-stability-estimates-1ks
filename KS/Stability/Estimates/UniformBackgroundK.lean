import KS.Stability.Estimates.UnitBackgroundCap
open Set
open scoped NNReal
namespace KS.Stability

theorem uniform_background_k (R : ℝ≥0) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ t : ℝ, 0 ≤ t →
      let k := D*Real.exp t
      1 ≤ k ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ), ‖h1D1 φ‖ ≤ (R:ℝ) →
        ∀ v ∈ Icc 1 t, ∀ x, |physicalKSHeightSlope φ hφ v x| ≤ k^3 := by
  obtain ⟨C,hC,H⟩ := unit_background_cap
  let D := (1+C)*(1+(R:ℝ))^2
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (show (1:ℝ) ≤ 1+R.val from le_add_of_nonneg_right R.property) (n:=2))
  refine ⟨D,hD,?_⟩
  intro t ht k
  have hk : 1 ≤ k := one_le_mul_of_one_le_of_one_le hD (Real.one_le_exp ht)
  refine ⟨hk,?_⟩
  intro φ hφ hR v hv x
  have he : 1 ≤ Real.exp (v/4) := Real.one_le_exp (by linarith only [hv.1])
  have he' : Real.exp (v/4)^2 ≤ Real.exp t := by
    rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; norm_num; linarith only [hv.1,hv.2]
  have hmult : 1+Real.exp (v/4)*R.val ≤ Real.exp (v/4)*(1+R.val) := by linarith
  have hp := pow_le_pow_left₀ (show 0 ≤ 1+Real.exp (v/4)*R.val from add_nonneg zero_le_one (mul_nonneg (Real.exp_pos _).le R.property)) hmult 2
  rw [mul_pow] at hp
  have hsq := hp.trans (mul_le_mul_of_nonneg_right he' (sq_nonneg _))
  have hbound := (H R φ hφ hR v hv.1 x).trans (mul_le_mul_of_nonneg_left hsq hC)
  refine hbound.trans (le_trans ?_ (show k ≤ k^3 from by simpa only [pow_one] using (pow_le_pow_right₀ hk (by decide : 1 ≤ 3))))
  change C*(Real.exp t*(1+R.val)^2) ≤ (1+C)*(1+R.val)^2*Real.exp t
  nlinarith only [mul_nonneg (Real.exp_pos t).le (sq_nonneg (1+R.val))]

end KS.Stability