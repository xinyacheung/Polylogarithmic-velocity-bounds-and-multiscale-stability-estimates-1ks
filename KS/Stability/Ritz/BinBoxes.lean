import KS.Stability.Ritz.BinnedPowers
import KS.Stability.ShockProfiles.ShootingIntegerJets
open Finset
namespace KS.Stability.ShotIntBox
def rowEntry (T : Table) (arg : ShotIntBox) : Table
  | 0,k => whole (if k=0 then -1 else 0)
  | n+1,k => if k<n+2 then (((T n k).mul (power arg k)).mul (power arg.conj (n+1-k))) else whole 0
theorem rowEntry_holds {ε : ℝ} {z ζ : ℂ} {T : Table} {arg : ShotIntBox} {N : ℕ} (a : arg.Holds ζ)
    (ht : ∀ n<N,∀ k : Fin (n+2),(T n k.val).Holds (shockCoefficients ε z n k))
    (n : ℕ) (hn : n≤N) (k : ℕ) : (rowEntry T arg n k).Holds (ritzSeriesEntry ε z ζ n k) := by
  cases n with
  | zero => by_cases hk : k=0 <;> simp only [rowEntry,ritzSeriesEntry,hk,ite_true,ite_false] <;> first | exact_mod_cast holds_whole (-1) | exact_mod_cast holds_whole 0
  | succ n =>
    by_cases hk : k<n+2
    · simp only [rowEntry,ritzSeriesEntry,dite_eq_left hk,ite_true,hk,ritzTrueMode]
      exact holds_mul (holds_mul (ht n (by omega) ⟨k,hk⟩) (holds_power a _)) (holds_power (holds_conj a) _)
    · simpa [rowEntry,ritzSeriesEntry,hk] using holds_whole 0
def binProduct (i j : ℕ) (a b : ℕ→ShotIntBox) (k : ℕ) :=
  finSum (i+1) fun s=>finSum (j+1) fun t=>if s.val+t.val=k then (a s.val).mul (b t.val) else whole 0
theorem binProduct_holds (i j : ℕ) (k : ℕ) {a b : ℕ→ℂ} {A B : ℕ→ShotIntBox}
    (ha : ∀ s : Fin (i+1),(A s.val).Holds (a s.val)) (hb : ∀ t : Fin (j+1),(B t.val).Holds (b t.val)) :
    (binProduct i j A B k).Holds (ritzBins i j a b k) := by
  apply holds_finSum;intro s
  apply holds_finSum;intro t
  split
  · exact holds_mul (ha s) (hb t)
  · simpa using holds_whole 0

end KS.Stability.ShotIntBox
