import KS.Stability.Ritz.ModeLedgerIndices
open scoped BigOperators
namespace KS.Stability.RitzModeLedger

private theorem list_range_sum {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ,ih]

theorem indexed_finset_sum {α : Type*} [AddCommMonoid α] (f : ℕ → ℕ → α) :
    (entries.map (fun a => f a.n a.k)).sum =
      ∑ n ∈ Finset.range 33, ∑ k : Fin (n+1), f n k.val := by
  rw [indexed_sum,list_range_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [list_range_sum,Fin.sum_univ_eq_sum_range]

end KS.Stability.RitzModeLedger