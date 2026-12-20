import KS.Stability.Ritz.CauchyBoxes
open Finset
namespace KS.Stability.ShotIntBox
def fastBinProduct (i j k : ℕ) (A B : ℕ→ShotIntBox) :=
  finSum (i+1) fun s=>if s.val≤k ∧ k-s.val≤j then (A s.val).mul (B (k-s.val)) else whole 0
theorem fastBinProduct_holds (i j k : ℕ) {a b : ℕ→ℂ} {A B : ℕ→ShotIntBox}
    (ha : ∀ s : Fin (i+1),(A s.val).Holds (a s.val)) (hb : ∀ t : Fin (j+1),(B t.val).Holds (b t.val)) :
    (fastBinProduct i j k A B).Holds (ritzBins i j a b k) := by
  apply holds_finSum;intro s
  split
  · rename_i h
    let t : Fin (j+1):=⟨k-s.val,by omega⟩
    have eq (u : Fin (j+1)) : s.val+u.val=k ↔ u=t := by
      constructor
      · intro H;apply Fin.ext;dsimp [t];omega
      · intro H;subst u;dsimp [t];omega
    simp only [eq,sum_ite_eq',mem_univ,ite_true]
    exact holds_mul (ha s) (hb t)
  · rename_i h
    have neq (u : Fin (j+1)) : s.val+u.val≠k := by have := u.isLt;omega
    simpa [neq] using holds_whole 0
def fastColumn (A B : Table) (n k : ℕ) :=
  finSum (n+1) fun i=>fastBinProduct i.val (n-i.val) k (A i.val) (B (n-i.val))
theorem fastColumn_holds {a b : ℕ→ℕ→ℂ} {A B : Table} (n k : ℕ)
    (hA : ∀ i ≤ n,∀ l ≤ i,(A i l).Holds (a i l)) (hB : ∀ i ≤ n,∀ l ≤ i,(B i l).Holds (b i l)) :
    (fastColumn A B n k).Holds (∑ i∈range (n+1),ritzBins i (n-i) (a i) (b (n-i)) k) := by
  rw [←Fin.sum_univ_eq_sum_range];apply holds_finSum;intro i
  exact fastBinProduct_holds _ _ _ (fun s=>hA _ (by have := i.isLt;omega) _ (by have := s.isLt;omega)) (fun t=>hB _ (Nat.sub_le ..) _ (by have := t.isLt;omega))
end KS.Stability.ShotIntBox
