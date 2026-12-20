import KS.Stability.Localization.PastJetNesting
import KS.Stability.Estimates.NormalizedCutoffJetProduct
open Set Filter
open scoped ContDiff
namespace KS.Stability
theorem reverse_joint_local_six_cutoff :
    ∃ χ : ℝ → ℝ, ContDiff ℝ 6 χ ∧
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

theorem reverse_joint_local_six_nesting (V : ℝ → ℝ → ℝ) (a b R : ℝ) (F : ℕ → ℝ → ℝ)
    (hAmp : ∀ t ∈ Icc a b, ∀ y ∈ Icc (-R) R, |V t y| ≤ 1)
    (hStep : ∀ (n : ℕ), n < 6 → ∀ (D τ y : ℝ), 0 ≤ D →
      a ≤ τ-1 → τ ≤ b → Icc (y-2) (y+2) ⊆ Icc (-R) R →
      (∀ u ∈ Icc (τ-1) τ, ∀ z ∈ Icc (y-2) (y+2),
        ∀ j ≤ n, |iteratedDeriv j (V u) z| ≤ D) →
      |iteratedDeriv (n+1) (V τ) y| ≤ F n D) :
    ∀ t ∈ Icc (a+6) b, ∀ y ∈ Icc (-R+12) (R-12),
      ∀ j ≤ 6, |iteratedDeriv j (V t) y| ≤ localJetCap F 6 := by
  have H (n : ℕ) (hn : n ≤ 6) :
      1 ≤ localJetCap F n ∧ ∀ t ∈ Icc (a+n) b, ∀ y ∈ Icc (-R+2*n) (R-2*n),
        ∀ j ≤ n, |iteratedDeriv j (V t) y| ≤ localJetCap F n := by
    induction n with
    | zero =>
      refine ⟨le_rfl,?_⟩
      intro t ht y hy j hj
      have e : j = 0 := by omega
      subst j
      change |iteratedDeriv 0 (V t) y| ≤ (1 : ℝ)
      simpa only [iteratedDeriv_zero] using hAmp t
        (by simpa only [Nat.cast_zero,add_zero] using ht) y
        (by simpa only [Nat.cast_zero,mul_zero,add_zero,sub_zero] using hy)
    | succ n ih =>
      obtain ⟨hD,HD⟩ := ih (Nat.le_of_succ_le hn)
      refine ⟨hD.trans (le_max_left _ _),?_⟩
      intro t ht y hy j hj
      have hta := ht.1
      have hyl := hy.1
      have hyu := hy.2
      push_cast at hta hyl hyu
      rcases lt_or_eq_of_le hj with hj|rfl
      · exact (HD t ⟨by linarith,ht.2⟩ y ⟨by linarith,by linarith⟩ j
          (Nat.lt_succ_iff.mp hj)).trans (le_max_left _ _)
      · refine (hStep n (by omega) (localJetCap F n) t y (zero_le_one.trans hD)
          (by linarith only [hta,Nat.cast_nonneg (α := ℝ) n]) ht.2 ?_ ?_).trans (le_max_right _ _)
        · intro z hz
          exact ⟨by linarith [hz.1,Nat.cast_nonneg (α := ℝ) n],
            by linarith [hz.2,Nat.cast_nonneg (α := ℝ) n]⟩
        · intro u hu z hz k hk
          exact HD u ⟨by linarith [hu.1],hu.2.trans ht.2⟩ z
            ⟨by linarith [hz.1],by linarith [hz.2]⟩ k hk
  simpa only [Nat.cast_ofNat,show (2 : ℝ)*6 = 12 by norm_num] using (H 6 le_rfl).2



end KS.Stability
