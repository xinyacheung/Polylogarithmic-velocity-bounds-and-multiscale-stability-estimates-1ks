import KS.Stability.Ritz.BinBoxes
open Finset
namespace KS.Stability.ShotIntBox
def cauchyColumn (a b : Table) (n k : ℕ) :=
  finSum (n+1) fun i=>binProduct i.val (n-i.val) (a i.val) (b (n-i.val)) k
theorem cauchyColumn_holds {a b : ℕ→ℕ→ℂ} {A B : Table} (n k : ℕ)
    (hA : ∀ i ≤ n,∀ l ≤ i,(A i l).Holds (a i l)) (hB : ∀ i ≤ n,∀ l ≤ i,(B i l).Holds (b i l)) :
    (cauchyColumn A B n k).Holds (∑ i∈range (n+1),ritzBins i (n-i) (a i) (b (n-i)) k) := by
  rw [←Fin.sum_univ_eq_sum_range]
  apply holds_finSum;intro i
  apply binProduct_holds
  · intro l;exact hA _ (by have := i.isLt;omega) _ (by have := l.isLt;omega)
  · intro l;exact hB _ (Nat.sub_le ..) _ (by have := l.isLt;omega)
def baseColumn (n k : ℕ) : ShotIntBox := whole (if n=0 ∧ k=0 then 1 else 0)
theorem finite_power_enclosure (a : ℕ→ℕ→ℂ) (A : Table) (B : ℕ→Table) (N P : ℕ)
    (ha : ∀ n ≤ N,∀ k ≤ n,(A n k).Holds (a n k))
    (base : ∀ n ≤ N,∀ k ≤ n,B 0 n k=baseColumn n k)
    (steps : ∀ p<P,∀ n ≤ N,∀ k ≤ n,B (p+1) n k=cauchyColumn A (B p) n k) :
    ∀ p ≤ P,∀ n ≤ N,∀ k ≤ n,(B p n k).Holds (ritzBinPower a p n k) := by
  intro p
  induction p with
  | zero =>
    intro _ n hn k hk;rw [base n hn k hk];by_cases h : n=0 ∧ k=0 <;> simp [baseColumn,ritzBinPower,h] <;> first | exact_mod_cast holds_whole 1 | exact_mod_cast holds_whole 0
  | succ p ih =>
    intro hp n hn k hk;rw [steps p (by omega) n hn k hk]
    exact cauchyColumn_holds n k (fun i hi=>ha i (hi.trans hn)) (fun i hi=>ih (by omega) i (hi.trans hn))

end KS.Stability.ShotIntBox
