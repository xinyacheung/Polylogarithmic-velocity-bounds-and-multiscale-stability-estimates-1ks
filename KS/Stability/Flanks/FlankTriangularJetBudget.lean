import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace KS.Stability

/-- The lower jets returned by a variable spatial normalizer cost
only one small factor in every order up to four. The larger common
cutoff is not raised to the order once more in the remainder. -/
theorem four_jet_triangular_budget (V J A : ℕ → ℝ) (B ε : ℝ)
    (hB : 0 ≤ B) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hV₀ : |V 0| ≤ B)
    (hJ : ∀ n, 0 < n → n ≤ 4 → |J n| ≤ B)
    (hA : ∀ n, 0 < n → n ≤ 4 → |A n| ≤ ε)
    (hrec : ∀ n, 0 < n → n ≤ 4 →
      V n = J n-∑ i ∈ Finset.range n, n.choose i*V i*A (n-i)) :
    ∀ n, n ≤ 4 → |V n| ≤ 17^n*B ∧ |V n-J n| ≤
      if n = 0 then |V 0-J 0| else 16*17^(n-1)*B*ε := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hz : n = 0
    · subst n
      simpa using hV₀
    have hn0 : 0 < n := Nat.pos_of_ne_zero hz
    let W : ℝ := 17^(n-1)*B*ε
    have hW : 0 ≤ W := by positivity
    have hs (i : ℕ) (hi : i ∈ Finset.range n) :
        |(n.choose i : ℝ)*V i*A (n-i)| ≤ (n.choose i : ℝ)*W := by
      have hin := Finset.mem_range.mp hi
      have hn' : 0 < n-i := Nat.sub_pos_of_lt hin
      have hI : |V i| ≤ 17^(n-1)*B := (ih i hin (hin.le.trans hn)).1.trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hB)
      rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n.choose i : ℝ))]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hI (hA (n-i) hn' ((Nat.sub_le _ _).trans hn))
        (abs_nonneg _) (by positivity)) (by positivity)
    have hsum : (∑ i ∈ Finset.range n, (n.choose i : ℝ)) ≤ 16 := by
      calc
        _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n)) (fun i _ _ => by positivity)
        _ = (2 : ℝ)^n := by exact_mod_cast Nat.sum_range_choose n
        _ ≤ 16 := calc
          _ ≤ (2 : ℝ)^4 := pow_le_pow_right₀ (by norm_num) hn
          _ = _ := by norm_num
    have hd : |V n-J n| ≤ 16*W := by
      rw [hrec n hn0 hn,sub_sub_cancel_left,abs_neg]
      calc
        _ ≤ ∑ i ∈ Finset.range n, |(n.choose i : ℝ)*V i*A (n-i)| := by simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.range n) (fun i => (n.choose i : ℝ)*V i*A (n-i))
        _ ≤ ∑ i ∈ Finset.range n, (n.choose i : ℝ)*W := Finset.sum_le_sum hs
        _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right hsum hW
    refine ⟨?_,?_⟩
    · have hJ' : |J n| ≤ 17^(n-1)*B :=
        (hJ n hn0 hn).trans (le_mul_of_one_le_left hB (one_le_pow₀ (by norm_num)))
      have hd' : 16*W ≤ 16*(17^(n-1)*B) := by
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hε₁) (by norm_num)
      calc
        _ = |(V n-J n)+J n| := by rw [sub_add_cancel]
        _ ≤ |V n-J n|+|J n| := abs_add_le _ _
        _ ≤ 16*W+17^(n-1)*B := add_le_add hd hJ'
        _ ≤ 16*(17^(n-1)*B)+17^(n-1)*B := add_le_add hd' le_rfl
        _ = _ := by
          rw [show (17 : ℝ)^n = 17^(n-1)*17 by
            rw [← pow_succ, Nat.sub_add_cancel hn0]]
          ring
    · rw [ite_eq_right hz]
      exact hd.trans_eq (by dsimp only [W]; ring)


end KS.Stability
