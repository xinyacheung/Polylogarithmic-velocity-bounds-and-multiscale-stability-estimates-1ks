import KS.Stability.ShockProfiles.ShootingIntegerResidual
import KS.Stability.ShockProfiles.SeriesActualRecursion
open Finset
namespace KS.Stability.ShotIntBox
def finSum : (n : ℕ) → (Fin n→ShotIntBox) → ShotIntBox
  | 0,_ => whole 0
  | n+1,f => (f 0).add (finSum n fun i=>f i.succ)
theorem holds_finSum (n : ℕ) (f : Fin n→ShotIntBox) (u : Fin n→ℂ)
    (h : ∀ i,(f i).Holds (u i)) : (finSum n f).Holds (∑ i,u i) := by
  induction n with
  | zero => simpa [finSum] using holds_whole 0
  | succ n ih => rw [Fin.sum_univ_succ];exact holds_add (h 0) (ih _ _ (fun i=>h i.succ))
abbrev Table := ℕ → ℕ → ShotIntBox
def mode (z : ShotIntBox) (n k : ℕ) :=
  ((whole k).mul z).add ((whole ((n+1-k:ℕ):ℤ)).mul z.conj)
def divisor (e z : ShotIntBox) (n k : ℕ) :=
  let b:=mode z n k
  (whole 2).mul (((whole 1).add ((b.mul b).mul b)).add (e.mul b))
def numerator (T : Table) (n k : ℕ) :=
  finSum n fun i=>finSum (i.val+2) fun s=>finSum (n-1-i.val+2) fun t=>
    if s.val+t.val=k then (T i.val s.val).mul (T (n-1-i.val) t.val) else whole 0
def rowCheck (T : Table) (e z : ShotIntBox) (n k : ℕ) : Bool :=
  if n=0 then decide (T 0 k=whole 1)
  else residualOK (numerator T n k) (divisor e z n k) (T n k)
theorem holds_mode {z : ShotIntBox} {v : ℂ} (hz : z.Holds v) (n : ℕ) (k : Fin (n+2)) :
    (mode z n k.val).Holds (shockMode v n k) := by
  simpa [mode,shockMode] using holds_add (holds_mul (holds_whole (k.val:ℤ)) hz)
    (holds_mul (holds_whole ((n+1-k.val:ℕ):ℤ)) (holds_conj hz))
theorem holds_divisor {e z : ShotIntBox} {ε : ℝ} {v : ℂ} (he : e.Holds ε) (hz : z.Holds v)
    (n : ℕ) (k : Fin (n+2)) : (divisor e z n k.val).Holds (shockDen ε v n k) := by
  have B:=holds_mode hz n k
  simpa [divisor,shockDen,pow_succ] using holds_mul (holds_whole 2)
    (holds_add (holds_add (holds_whole 1) (holds_mul (holds_mul B B) B)) (holds_mul he B))
theorem holds_checked_table {e z : ShotIntBox} {ε : ℝ} {v : ℂ} (he : e.Holds ε) (hz : z.Holds v)
    (T : Table) (N : ℕ) (check : ∀ n<N,∀ k : Fin (n+2),rowCheck T e z n k.val=true) :
    ∀ n<N,∀ k : Fin (n+2),(T n k.val).Holds (shockCoefficients ε v n k) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn k
    have H:=check n hn k
    rw [shockCoefficients];by_cases h : n=0
    · subst n;simp only [rowCheck,ite_true,decide_eq_true_eq] at H
      rw [H];simpa using holds_whole 1
    · rw [ite_eq_right h];simp only [rowCheck,ite_eq_right h] at H
      apply holds_residual _ (holds_divisor he hz n k) H
      apply holds_finSum; intro i
      apply holds_finSum; intro s
      apply holds_finSum; intro t
      have eq : shockBin i s t=k ↔ s.val+t.val=k.val := Fin.ext_iff
      simp only [eq];split
      · exact holds_mul (ih _ i.isLt (by omega) s) (ih _ (by have := i.isLt;omega) (by omega) t)
      · simpa using holds_whole 0

end KS.Stability.ShotIntBox
