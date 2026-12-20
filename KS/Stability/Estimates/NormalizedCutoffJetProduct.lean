import KS.Stability.Localization.CutoffFluxDerivativeShift
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

open Set Filter
open scoped BigOperators ContDiff Topology

namespace KS.Stability

/-- A fixed normalized cutoff for the one-unit past cylinder. -/
theorem exists_normalized_local_cutoff :
    ∃ χ : ℝ → ℝ, ContDiff ℝ 4 χ ∧
      (∀ x ∈ Ioo (-1 : ℝ) 1, χ x = 1) ∧
      (∀ x ∉ Icc (-2 : ℝ) 2, χ x = 0) ∧ (∀ x, |χ x| ≤ 1) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  refine ⟨χ,χ.contDiff,?_,?_,?_⟩
  · intro x hx
    apply χ.one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero]
    exact abs_le.mpr ⟨hx.1.le,hx.2.le⟩
  · intro x hx
    by_contra h
    have hS : x ∈ Function.support χ := h
    rw [χ.support_eq,Metric.mem_ball,Real.dist_eq,sub_zero] at hS
    exact hx ⟨(abs_lt.mp hS).1.le,(abs_lt.mp hS).2.le⟩
  · intro x
    rw [abs_of_nonneg (χ.nonneg (x := x))]
    exact χ.le_one (x := x)

/-- Pointwise Leibniz bound with no differentiated quantity outside
the true protected region. -/
theorem iteratedDeriv_mul_of_local_jet_bound (n : ℕ) {f g : ℝ → ℝ} {x A B : ℝ}
    (hF : ContDiffAt ℝ n f x) (hG : ContDiffAt ℝ n g x)
    (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hf : ∀ j ≤ n, |iteratedDeriv j f x| ≤ A)
    (hg : ∀ j ≤ n, |iteratedDeriv j g x| ≤ B) :
    |iteratedDeriv n (f*g) x| ≤ (∑ j ∈ Finset.range (n+1), (n.choose j : ℝ))*A*B := by
  rw [iteratedDeriv_mul hF hG]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ)*A*B := by
      apply Finset.sum_le_sum
      intro j hj
      have h := Finset.mem_range.mp hj
      rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hf j (by omega)) (Nat.cast_nonneg _))
        (hg (n-j) (Nat.sub_le _ _)) (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hA)
    _ = _ := by simp only [Finset.sum_mul]


end KS.Stability
