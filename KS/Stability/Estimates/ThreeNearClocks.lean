import KS.Stability.PhysicalSpace.NearClocks

open Set Filter MeasureTheory
open scoped BigOperators
namespace KS.Stability

/-- Only three clocks multiply the energy of the source cell. All other
terms keep their own receiving mass and their own clock. -/
theorem three_near_clocks (j : ℤ) (b y : ℤ → ℝ) (D : ℝ)
    (hb : ∀ i, 0 ≤ b i) (hD : 0 ≤ D)
    (hy : ∀ i, (i-j).natAbs ≤ 1 → (y i)^2 ≤ D) :
    (∑' i, b i*(y i)^2) ≤ (b (j-1)+b j+b (j+1))*D +
      ∑' i : ℤ, b i*(if 2 ≤ (i-j).natAbs then y i else 0)^2 := by
  let F := fun i : ℤ => b i*(y i)^2
  let H := fun i : ℤ => b i*(if 2 ≤ (i-j).natAbs then y i else 0)^2
  have hh (i : ℤ) : 0 ≤ H i := mul_nonneg (hb i) (sq_nonneg _)
  by_cases hs : Summable F
  · have hsH := hs.of_nonneg_of_le hh (show ∀ i, H i ≤ F i from by
      intro i
      dsimp [H,F]
      split_ifs
      · exact le_rfl
      · simpa using mul_nonneg (hb i) (sq_nonneg (y i)))
    have hn := (((hasSum_ite_eq (j-1) (F (j-1))).add (hasSum_ite_eq j (F j))).add
      (hasSum_ite_eq (j+1) (F (j+1)))).add hsH.hasSum
    have he : HasSum F (F (j-1)+F j+F (j+1)+∑' i, H i) := by
      apply hn.congr
      intro I
      apply Finset.sum_congr rfl
      intro i hi
      dsimp only [H,F,Pi.add_apply]
      split_ifs <;> first | omega | (subst_vars; ring)
    change (∑' i, F i) ≤ _ + ∑' i, H i
    rw [he.tsum_eq]
    gcongr
    dsimp [F]
    rw [add_mul,add_mul]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hy _ (by simp)) (hb _))
      (mul_le_mul_of_nonneg_left (hy _ (by simp)) (hb _)))
      (mul_le_mul_of_nonneg_left (hy _ (by simp)) (hb _))
  · change (∑' i, F i) ≤ _ + ∑' i, H i
    rw [tsum_eq_zero_of_not_summable hs]
    exact add_nonneg (mul_nonneg (add_nonneg (add_nonneg (hb _) (hb _)) (hb _)) hD)
      (tsum_nonneg hh)

end KS.Stability