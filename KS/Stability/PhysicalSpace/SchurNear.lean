import KS.Stability.Clamped.DaviesFarWindow
import KS.Stability.Estimates.GeometricSchur
import KS.Stability.Estimates.RealCellOccupation

open Set Filter MeasureTheory
open scoped NNReal BigOperators Function
namespace KS.Stability

/-- Only the three near-cell bounds are supplied. All far terms in the
occupation estimate follow from the verified physical propagation. -/
theorem physical_schur_from_near (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (k Q : ℝ) (hk : 1 ≤ k) (hQ₀ : 0 ≤ Q)
    (hM : ∀ r ∈ Icc (s : ℝ) ((s : ℝ)+T), ∀ x, |physicalKSHeightSlope φ hφ r x| ≤ k^3)
    (hQ : ∀ r ∈ Icc (s : ℝ) ((s : ℝ)+T), ∀ x, |deriv (physicalKSHeightSlope φ hφ r) x| ≤ Q*k^4)
    (o W : ℝ) (hW : 0 < W) (hwidth : 2*(53+Q)*k^3*(T : ℝ) ≤ W) (hscale : 1 ≤ k*W)
    (N : ℝ) (hN : 0 ≤ N) (f : realL2Space) :
    let S := fun n : ℤ => Ico (o+(n : ℝ)*W) (o+((n : ℝ)+1)*W)
    let U := windowU φ hφ s T hs
    let q := Real.exp (-1/4)
    let C := (max N (Real.sqrt 2)/q)*((1-q)⁻¹+(1-q)⁻¹*q)
    (∀ i j : ℤ, (i-j).natAbs ≤ 1 → ∀ t (g : realL2Space),
      (∀ᵐ x ∂volume, x ∉ S j → g.val x = 0) →
      ‖blockProjection (S i) measurableSet_Ico (U g t)‖ ≤ N*‖g‖) →
    let M := fun i => ⨆ t, ‖blockProjection (S i) measurableSet_Ico (U f t)‖
    Summable (fun i => (M i)^2) ∧ (∑' i, (M i)^2) ≤ C*C*‖f‖^2 := by
  intro S U q C near
  let K (i j : ℤ) := if (i-j).natAbs ≤ 1 then N else Real.sqrt 2*q^((i-j).natAbs-1)
  have hq : 0 < q := Real.exp_pos _
  have hq' : q < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hK (i j : ℤ) : 0 ≤ K i j := by dsimp [K]; split_ifs <;> positivity
  have H := near_far_geometric_majorant K N (Real.sqrt 2) q hN hq hq'.le
    (fun i j h => by simp [K,h]) (fun i j h => by simp [K,show ¬(i-j).natAbs ≤ 1 by omega])
  obtain ⟨hrow,hcol⟩ := geometric_schur_clocks K _ q
    (div_nonneg (hN.trans (le_max_left _ _)) hq.le) hq.le hq' H
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have he (j : ℤ) (x : ℝ) : x ∈ S j ↔ ⌊(x-o)/W⌋ = j := by
    rw [Int.floor_eq_iff,le_div_iff₀ hW,div_lt_iff₀ hW]
    change _ ≤ x ∧ x < _ ↔ _
    constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith
  have hd : Pairwise (Disjoint on S) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x h₁ h₂ => hij (((he i x).mp h₁).symm.trans ((he j x).mp h₂))
  have hcover : (⋃ j, S j) = univ := eq_univ_of_forall fun x => mem_iUnion.mpr ⟨_,(he _ x).mpr rfl⟩
  apply real_cell_occupation S (fun _ => measurableSet_Ico) hd hcover U f K C C hC hC hK hrow hcol
  intro i j t g hg
  by_cases hn : (i-j).natAbs ≤ 1
  · simpa only [K,ite_eq_left hn] using near i j hn t g hg
  · have hh : 2 ≤ (i-j).natAbs := by omega
    have H := davies_far_window φ hφ s T hs k Q hk hQ₀ hM hQ o W hW hwidth i j hh t g hg
    apply H.trans
    unfold K
    rw [ite_eq_right hn]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    dsimp only [q]
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    rw [Nat.cast_sub (by omega : 1 ≤ (i-j).natAbs),Nat.cast_one]
    have h := mul_le_mul_of_nonneg_right hscale (show 0 ≤ ((i-j).natAbs : ℝ)-1 by apply sub_nonneg.mpr; exact_mod_cast (show 1 ≤ (i-j).natAbs by omega))
    linarith only [h]

end KS.Stability
