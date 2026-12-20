import KS.Stability.FiniteIntervals.HLReentryStoppingRate
namespace KS.Stability
/-- First finite level below the fixed contraction threshold. Including the
one-step lower bound keeps the final child radius positive independently of L. -/
theorem finite_HL_reentry_first_stop {s B F : ℝ} (sp : 0<s) (ss : s<1)
    (fp : 0<F) (big : F≤B) :
    ∃ n : ℕ, 0<n ∧ s*F≤s^n*B ∧ s^n*B<F ∧ ∀ i<n,F≤s^i*B := by
  classical
  have bp := fp.trans_le big
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (div_pos fp bp) ss
  have ex : ∃ n : ℕ,s^n*B<F := ⟨m,(lt_div_iff₀ bp).mp hm⟩
  let n := Nat.find ex
  have last : s^n*B<F := Nat.find_spec ex
  have early (i : ℕ) (less : i<n) : F≤s^i*B := le_of_not_gt (Nat.find_min ex less)
  have n0 : n≠0 := by intro z; rw [z,pow_zero,one_mul] at last; linarith
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero n0
  have prev := early i (by omega)
  refine ⟨n,Nat.pos_of_ne_zero n0,?_,last,early⟩
  rw [hi,pow_succ]; nlinarith only [mul_le_mul_of_nonneg_left prev sp.le]
end KS.Stability
