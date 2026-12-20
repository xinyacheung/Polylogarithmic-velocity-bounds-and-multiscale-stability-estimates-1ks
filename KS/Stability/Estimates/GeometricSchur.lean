import KS.Stability.Estimates.BlockSchur

open scoped BigOperators
namespace KS.Stability

/-- An integer-displacement geometric majorant has uniformly bounded row
and column sums on every finite set of physical cells. -/
theorem geometric_schur_clocks (K : ℤ → ℤ → ℝ) (A q : ℝ)
    (hA : 0 ≤ A) (hq : 0 ≤ q) (hq' : q < 1)
    (h : ∀ i j, K i j ≤ A*q^(i-j).natAbs) :
    (∀ i (J : Finset ℤ), ∑ j ∈ J, K i j ≤ A*((1-q)⁻¹ + (1-q)⁻¹*q)) ∧
    (∀ j (I : Finset ℤ), ∑ i ∈ I, K i j ≤ A*((1-q)⁻¹ + (1-q)⁻¹*q)) := by
  let F := fun k : ℤ => q^k.natAbs
  have hn := hasSum_geometric_of_lt_one hq hq'
  have hs : HasSum F ((1-q)⁻¹ + (1-q)⁻¹*q) := by
    apply HasSum.of_nat_of_neg_add_one
    · simpa [F] using hn
    · change HasSum (fun n : ℕ => q^(n+1)) _
      simpa only [pow_succ] using hn.mul_right q
  have H (s : Finset ℤ) (e : ℤ ↪ ℤ) :
      ∑ k ∈ s, A*F (e k) ≤ A*((1-q)⁻¹ + (1-q)⁻¹*q) := by
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hA
    rw [← hs.tsum_eq, ← Finset.sum_map]
    exact hs.summable.sum_le_tsum _ (fun k _ => pow_nonneg hq _)
  constructor
  · intro i J
    exact (Finset.sum_le_sum (fun j _ => h i j)).trans
      (H J ⟨fun j => i-j,fun _ _ hij => by dsimp at hij; omega⟩)
  · intro j I
    exact (Finset.sum_le_sum (fun i _ => h i j)).trans
      (H I ⟨fun i => i-j,fun _ _ hij => by dsimp at hij; omega⟩)


/-- The diagonal and its two neighbors use the single-block estimate.
Beyond them the first gap is free in the Davies decay. -/
theorem near_far_geometric_majorant (K : ℤ → ℤ → ℝ) (N D q : ℝ)
    (hN : 0 ≤ N) (hq : 0 < q) (hq' : q ≤ 1)
    (near : ∀ i j, (i-j).natAbs ≤ 1 → K i j ≤ N)
    (far : ∀ i j, 2 ≤ (i-j).natAbs → K i j ≤ D*q^((i-j).natAbs-1)) :
    ∀ i j, K i j ≤ (max N D/q)*q^(i-j).natAbs := by
  intro i j
  let d := (i-j).natAbs
  change K i j ≤ (max N D/q)*q^d
  have hn := near i j
  have hf := far i j
  change d ≤ 1 → _ at hn
  change 2 ≤ d → _ at hf
  by_cases hz : d = 0
  · rw [hz,pow_zero,mul_one]
    exact (hn (by omega)).trans ((le_div_iff₀ hq).mpr
      ((mul_le_mul_of_nonneg_left hq' hN).trans (by simp)))
  · have he : (max N D/q)*q^d = max N D*q^(d-1) := by
      conv_lhs => rw [show d=(d-1)+1 by omega, pow_succ]
      field_simp
    rw [he]
    by_cases h : d ≤ 1
    · simpa [show d-1=0 by omega] using (hn h).trans (le_max_left N D)
    · exact (hf (by omega)).trans (mul_le_mul_of_nonneg_right (le_max_right N D) (pow_nonneg hq.le _))

end KS.Stability
