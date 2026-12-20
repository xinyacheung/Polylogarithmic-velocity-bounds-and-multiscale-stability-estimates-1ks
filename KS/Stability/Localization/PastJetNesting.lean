import KS.Stability.Estimates.NormalizedRecentering

open Set
open scoped ContDiff

namespace KS.Stability

/-- Successive bounds keep the previous derivative levels. -/
noncomputable def localJetCap (F : ℕ → ℝ → ℝ) : ℕ → ℝ :=
  Nat.rec 1 fun n D => max D (F n D)

theorem one_le_localJetCap (F : ℕ → ℝ → ℝ) (n : ℕ) : 1 ≤ localJetCap F n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (le_max_left _ _)

/-- The j-th unit-age estimate spends two spatial units on each side.
The next nonlinear flux is tested on its full past cylinder. -/
theorem local_past_four_jet_nesting (V : ℝ → ℝ → ℝ) (a b R : ℝ) (F : ℕ → ℝ → ℝ)
    (hAmp : ∀ t ∈ Icc a b, ∀ y ∈ Icc (-R) R, |V t y| ≤ 1)
    (hStep : ∀ (n : ℕ), n < 4 → ∀ (D τ y : ℝ), 0 ≤ D →
      a ≤ τ-1 → τ ≤ b → Icc (y-2) (y+2) ⊆ Icc (-R) R →
      (∀ u ∈ Icc (τ-1) τ, ∀ z ∈ Icc (y-2) (y+2),
        ∀ j ≤ n, |iteratedDeriv j (V u) z| ≤ D) →
      |iteratedDeriv (n+1) (V τ) y| ≤ F n D) :
    ∀ t ∈ Icc (a+4) b, ∀ y ∈ Icc (-R+8) (R-8),
      ∀ j ≤ 4, |iteratedDeriv j (V t) y| ≤ localJetCap F 4 := by
  have H (n : ℕ) (hn : n ≤ 4) :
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
  simpa only [Nat.cast_ofNat,show (2 : ℝ)*4 = 8 by norm_num] using (H 4 le_rfl).2


end KS.Stability
