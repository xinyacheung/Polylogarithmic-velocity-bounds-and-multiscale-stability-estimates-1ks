import KS.Stability.Clamped.DaviesSigmoid
import KS.Stability.Clamped.DaviesCellWeights

open Set MeasureTheory
open scoped ENNReal
namespace KS.Stability

/-- Two arbitrary ordered physical cells select opposite signs of the same
bounded receiver weight; the loss of one cell width accounts for both edges. -/
theorem davies_cell_geometry (o W k : ℝ) (_hW : 0 < W) (hk : 0 < k)
    (i j : ℤ) (hne : i ≠ j) :
    let S := fun n : ℤ => Ico (o+(n : ℝ)*W) (o+((n : ℝ)+1)*W)
    let d := k*W*(((i-j).natAbs : ℝ)-1)
    ∃ m z : ℝ, |m| = k ∧ (∀ x ∈ S i, 1/2 ≤ daviesWeight m z x) ∧
      ∀ x ∈ S j, daviesWeight m z x ≤ Real.exp (-d) := by
  intro S d
  rcases lt_or_gt_of_ne hne with h | h
  · let z := o+((i : ℝ)+1)*W
    refine ⟨-k,z,by simp [abs_of_pos hk],?_,?_⟩
    · intro x hx
      exact (davies_weight_separation (-k) z x d).1 (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hk.le) (sub_nonpos.mpr hx.2.le))
    · intro x hx
      have ha : ((i-j).natAbs : ℝ) = (j:ℝ)-(i:ℝ) := by
        have H : ((i-j).natAbs : ℤ) = j-i := by rw [Int.natCast_natAbs,abs_of_neg (sub_neg.mpr h)]; omega
        simpa only [Int.cast_natCast,Int.cast_sub] using congrArg (fun n : ℤ => (n : ℝ)) H
      apply (davies_weight_separation (-k) z x d).2
      dsimp only [d,z]
      rw [ha]
      linarith only [mul_le_mul_of_nonneg_left hx.1 hk.le]
  · let z := o+(i : ℝ)*W
    refine ⟨k,z,abs_of_pos hk,?_,?_⟩
    · intro x hx
      exact (davies_weight_separation k z x d).1 (mul_nonneg hk.le (sub_nonneg.mpr hx.1))
    · intro x hx
      have ha : ((i-j).natAbs : ℝ) = (i:ℝ)-(j:ℝ) := by
        have H : ((i-j).natAbs : ℤ) = i-j := by rw [Int.natCast_natAbs,abs_of_pos (sub_pos.mpr h)]
        simpa only [Int.cast_natCast,Int.cast_sub] using congrArg (fun n : ℤ => (n : ℝ)) H
      apply (davies_weight_separation k z x d).2
      dsimp only [d,z]
      rw [ha]
      linarith only [mul_le_mul_of_nonneg_left hx.2.le hk.le]

/-- The density weight and its L² multiplier are distinct: block norms
receive the square root of the energy decay. -/
theorem davies_sqrt_weight (m z : ℝ) :
    let w := daviesWeight m z
    let ψ := fun x => (Real.sqrt (w x) : ℂ)
    MemLp ψ ∞ volume ∧ ∀ x,
      (1/2 ≤ w x → 1 ≤ Real.sqrt 2*‖ψ x‖) ∧
      ∀ d : ℝ, w x ≤ Real.exp (-d) → ‖ψ x‖ ≤ Real.exp (-d/2) := by
  intro w ψ
  have H := davies_weight_caps m z
  have he (x : ℝ) : ‖ψ x‖ = Real.sqrt (w x) := by simp [ψ,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨memLp_top_of_bound ((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp H.1.continuous)).aestronglyMeasurable)
    1 (.of_forall fun x => by rw [he]; simpa using Real.sqrt_le_sqrt (H.2 x).2.1),?_⟩
  intro x
  rw [he]
  refine ⟨fun h => ?_,fun d hd => ?_⟩
  · rw [← Real.sqrt_mul (by norm_num)]
    exact Real.one_le_sqrt.mpr (by linarith)
  · rw [Real.exp_half]
    exact Real.sqrt_le_sqrt hd

end KS.Stability
