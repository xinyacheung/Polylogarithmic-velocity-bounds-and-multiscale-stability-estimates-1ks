import KS.Stability.ShockProfiles.ShootingComplexBox
import KS.Stability.ShockProfiles.SeriesActualRecursion
open Finset
namespace KS.Stability
namespace ShockBox
def finSum : (n : ℕ) → (Fin n → ShockBox) → ShockBox
  | 0, _ => realQ 0
  | n+1, f => (f 0).plus (finSum n (fun i => f i.succ))
theorem holds_finSum (n : ℕ) (f : Fin n → ShockBox) (v : Fin n → ℂ)
    (h : ∀ i,(f i).Holds (v i)) : (finSum n f).Holds (∑ i,v i) := by
  induction n with
  | zero => simpa [finSum] using holds_real 0
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact holds_plus (h 0) (ih _ _ (fun i => h i.succ))
def modeBox (z : ShockBox) (n k : ℕ) :=
  ((realQ k).times z).plus ((realQ ((n+1-k:ℕ):ℚ)).times z.conj)
def denBox (e z : ShockBox) (n k : ℕ) :=
  (realQ 2).times (((realQ 1).plus ((modeBox z n k).power 3)).plus (e.times (modeBox z n k)))
theorem holds_modeBox {z : ShockBox} {v : ℂ} (hz : z.Holds v) (n : ℕ) (k : Fin (n+2)) :
    (modeBox z n k.val).Holds (shockMode v n k) := by
  simpa [modeBox,shockMode] using holds_plus (holds_times (holds_real (k.val:ℚ)) hz)
    (holds_times (holds_real ((n+1-k.val:ℕ):ℚ)) (holds_conj hz))
theorem holds_denBox {e z : ShockBox} {ε : ℝ} {v : ℂ} (he : e.Holds ε) (hz : z.Holds v)
    (n : ℕ) (k : Fin (n+2)) : (denBox e z n k.val).Holds (shockDen ε v n k) := by
  have H := holds_modeBox hz n k
  simpa [denBox,shockDen] using holds_times (holds_real 2)
    (holds_plus (holds_plus (holds_real 1) (holds_power H 3)) (holds_times he H))
abbrev Table := ℕ → ℕ → ShockBox
def cell (e z : ShockBox) (T : Table) (n : ℕ) (k : Fin (n+2)) : ShockBox :=
  if n=0 then realQ 1 else
    let num := finSum n fun i => finSum (i.val+2) fun s => finSum (n-1-i.val+2) fun t =>
      if shockBin i s t=k then (T i.val s.val).times (T (n-1-i.val) t.val) else realQ 0
    num.times (((denBox e z n k.val).recip).getD (realQ 0))
def table (e z : ShockBox) : ℕ → Table
  | 0 => fun _ _ => realQ 0
  | n+1 =>
    let prev := table e z n
    let row := Vector.ofFn (cell e z prev n)
    fun i k => if i=n then if h : k<n+2 then row[k] else realQ 0 else prev i k
def Valid (T : Table) (ε : ℝ) (z : ℂ) (N : ℕ) :=
  ∀ i<N, ∀ k : Fin (i+2), (T i k.val).Holds (shockCoefficients ε z i k)
theorem holds_cell {e z : ShockBox} {ε : ℝ} {v : ℂ} (he : e.Holds ε) (hz : z.Holds v)
    (n : ℕ) (k : Fin (n+2)) (T : Table) (hp : Valid T ε v n)
    (divs : n≠0 → ((denBox e z n k.val).recip).isSome=true) :
    (cell e z T n k).Holds (shockCoefficients ε v n k) := by
  rw [shockCoefficients]; unfold cell
  split
  · simpa using holds_real 1
  · rename_i hn
    obtain ⟨den,hd⟩ := Option.isSome_iff_exists.mp (divs hn)
    simp only [hd,Option.getD_some,div_eq_mul_inv]
    apply holds_times _ (holds_recip (holds_denBox he hz n k) hd)
    apply holds_finSum; intro i
    apply holds_finSum; intro s
    apply holds_finSum; intro t
    split
    · exact holds_times (hp _ i.isLt s) (hp _ (by have := i.isLt;omega) t)
    · simpa using holds_real 0
theorem holds_table {e z : ShockBox} {ε : ℝ} {v : ℂ} (he : e.Holds ε) (hz : z.Holds v)
    (N : ℕ) (divs : ∀ i<N, i≠0 → ∀ k : Fin (i+2), ((denBox e z i k.val).recip).isSome=true) :
    Valid (table e z N) ε v N := by
  induction N with
  | zero => intro i hi; omega
  | succ n ih =>
    have prev := ih (fun i hi => divs i (by omega))
    intro i hi k
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|eq
    · simpa [table,h.ne] using prev i h k
    · subst i
      simpa [table,k.isLt] using holds_cell he hz n k _ prev (fun hn => divs n (by omega) hn k)
end ShockBox

end KS.Stability