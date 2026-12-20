module

public import KS.Stability.ShortComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Uniqueness in the full continuous weighted mild class on every finite interval

The comparison step depends internally on the norms of the two given trajectories.
There is no small-time or prescribed-ball assumption in the uniqueness theorem.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped NNReal Topology

namespace KS

theorem exists_comparison_step (K : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ K * δ ^ (5 / 8 : ℝ) ≤ 1 / 2 := by
  have hc : Continuous (fun δ : ℝ => K * δ ^ (5 / 8 : ℝ)) :=
    continuous_const.mul (Real.continuous_rpow_const (by norm_num))
  have hlim : Tendsto (fun δ : ℝ => K * δ ^ (5 / 8 : ℝ)) (𝓝 0) (𝓝 0) := by
    simpa only [Real.zero_rpow (by norm_num : (5 / 8 : ℝ) ≠ 0), mul_zero] using hc.tendsto 0
  obtain ⟨ε, hε, hbound⟩ := Metric.eventually_nhds_iff.mp
    (hlim.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨ε / 2, half_pos hε, (hbound ?_).le⟩
  simpa only [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)] using half_lt_self hε

def comparisonGrid (T : ℝ≥0) (δ : ℝ) (n : ℕ) : ℝ := min ((n : ℝ) * δ) (T : ℝ)

theorem comparisonGrid_nonneg (T : ℝ≥0) (δ : ℝ) (hδ : 0 ≤ δ) (n : ℕ) :
    0 ≤ comparisonGrid T δ n := le_min (mul_nonneg (Nat.cast_nonneg n) hδ) T.property

theorem comparisonGrid_le (T : ℝ≥0) (δ : ℝ) (n : ℕ) : comparisonGrid T δ n ≤ (T : ℝ) :=
  min_le_right _ _

theorem comparisonGrid_zero (T : ℝ≥0) (δ : ℝ) : comparisonGrid T δ 0 = 0 := by
  simp only [comparisonGrid, Nat.cast_zero, zero_mul,
    min_eq_left (show (0 : ℝ) ≤ (T : ℝ) from T.property)]

theorem comparisonGrid_mono (T : ℝ≥0) (δ : ℝ) (hδ : 0 ≤ δ) (n : ℕ) :
    comparisonGrid T δ n ≤ comparisonGrid T δ (n + 1) :=
  le_min ((min_le_left _ _).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ n)) hδ)) (min_le_right _ _)

theorem comparisonGrid_step_le (T : ℝ≥0) (δ : ℝ) (hδ : 0 ≤ δ) (n : ℕ) :
    comparisonGrid T δ (n + 1) - comparisonGrid T δ n ≤ δ := by
  have hnext : comparisonGrid T δ (n + 1) ≤ (n : ℝ) * δ + δ := by
    simpa only [comparisonGrid, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using
      (min_le_left (((n + 1 : ℕ) : ℝ) * δ) (T : ℝ))
  by_cases h : (n : ℝ) * δ ≤ (T : ℝ)
  · change comparisonGrid T δ (n + 1) - min ((n : ℝ) * δ) (T : ℝ) ≤ δ
    simpa only [min_eq_left h] using (sub_le_iff_le_add'.mpr hnext)
  · simpa only [comparisonGrid, min_eq_right (le_of_not_ge h)] using
      (sub_nonpos.mpr (comparisonGrid_le T δ (n + 1))).trans hδ

theorem comparisonGrid_reaches (T : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, comparisonGrid T δ N = (T : ℝ) := by
  obtain ⟨N, hN⟩ := Archimedean.arch (T : ℝ) hδ
  exact ⟨N, min_eq_right (by simpa only [nsmul_eq_mul] using hN)⟩

theorem weightedMildSolution_unique (η : ℝ) (T : ℝ≥0) (f : L2) (u v : Trajectory T)
    (hu : IsWeightedMildSolution η T f u) (hv : IsWeightedMildSolution η T f v) : u = v := by
  obtain ⟨δ, hδ, hsmall⟩ := exists_comparison_step (shortComparisonConstant η T u v)
  have hprop : ∀ n : ℕ, ∀ t : TimeInterval T,
      (t : ℝ) ≤ comparisonGrid T δ n → u t = v t := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have ht0 : t = initialTime T := Subtype.ext
        (le_antisymm (ht.trans_eq (comparisonGrid_zero T δ)) t.property.1)
      exact (congrArg u ht0).trans
        ((hu.initial η T f u).trans ((hv.initial η T f v).symm.trans (congrArg v ht0.symm)))
    | succ n ih =>
      exact mild_eq_on_prefix_of_small η
        (b := ⟨comparisonGrid T δ (n + 1), comparisonGrid_nonneg T δ hδ.le (n + 1)⟩)
        (comparisonGrid_le T δ (n + 1)) f u v hu hv (comparisonGrid T δ n)
        (comparisonGrid_nonneg T δ hδ.le n) (comparisonGrid_mono T δ hδ.le n) ih
        ((mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (sub_nonneg.mpr (comparisonGrid_mono T δ hδ.le n))
            (comparisonGrid_step_le T δ hδ.le n) (by norm_num))
          (shortComparisonConstant_nonneg η T u v)).trans hsmall)
  obtain ⟨N, hN⟩ := comparisonGrid_reaches T δ hδ
  exact ContinuousMap.ext (fun t => hprop N t (t.property.2.trans_eq hN.symm))

theorem mildMap_fixedPoint_unique (η : ℝ) (T : ℝ≥0) (f : L2) (u v : Trajectory T)
    (hu : mildMap η T f u = u) (hv : mildMap η T f v = v) : u = v :=
  weightedMildSolution_unique η T f u v
    ((isWeightedMildSolution_iff η T f u).mpr hu)
    ((isWeightedMildSolution_iff η T f v).mpr hv)

theorem weightedMildSolution_prefix_unique (η : ℝ) {b T₀ T₁ : ℝ≥0}
    (h₀ : b ≤ T₀) (h₁ : b ≤ T₁) (f : L2) (u : Trajectory T₀) (v : Trajectory T₁)
    (hu : IsWeightedMildSolution η T₀ f u) (hv : IsWeightedMildSolution η T₁ f v) :
    prefixRestrict h₀ u = prefixRestrict h₁ v :=
  weightedMildSolution_unique η b f _ _ (hu.prefix η h₀ f u) (hv.prefix η h₁ f v)

theorem weightedMildSolution_common_prefix (η : ℝ) (T₀ T₁ : ℝ≥0)
    (f : L2) (u : Trajectory T₀) (v : Trajectory T₁)
    (hu : IsWeightedMildSolution η T₀ f u) (hv : IsWeightedMildSolution η T₁ f v) :
    prefixRestrict (min_le_left T₀ T₁) u = prefixRestrict (min_le_right T₀ T₁) v :=
  weightedMildSolution_prefix_unique η (min_le_left T₀ T₁) (min_le_right T₀ T₁) f u v hu hv

theorem localSolution_unique (η : ℝ) (R₀ : ℝ≥0) (f : InitialBall R₀)
    (u : Trajectory (localTime η R₀))
    (hu : IsWeightedMildSolution η (localTime η R₀) f.val u) : u = localSolution η R₀ f :=
  weightedMildSolution_unique η (localTime η R₀) f.val u (localSolution η R₀ f) hu
    (localSolution_isWeightedMildSolution η R₀ f)

theorem localSolution_unique_fixedPoint (η : ℝ) (R₀ : ℝ≥0) (f : InitialBall R₀)
    (u : Trajectory (localTime η R₀))
    (hu : mildMap η (localTime η R₀) f.val u = u) : u = localSolution η R₀ f :=
  localSolution_unique η R₀ f u ((isWeightedMildSolution_iff η _ _ _).mpr hu)

theorem localSolution_common_prefix (η : ℝ) (R₀ R₁ : ℝ≥0)
    (f₀ : InitialBall R₀) (f₁ : InitialBall R₁) (hf : f₀.val = f₁.val) :
    prefixRestrict (min_le_left (localTime η R₀) (localTime η R₁)) (localSolution η R₀ f₀) =
      prefixRestrict (min_le_right (localTime η R₀) (localTime η R₁)) (localSolution η R₁ f₁) := by
  apply weightedMildSolution_common_prefix η (localTime η R₀) (localTime η R₁) f₀.val _ _
    (localSolution_isWeightedMildSolution η R₀ f₀)
  simpa only [hf] using localSolution_isWeightedMildSolution η R₁ f₁

end KS
