import KS.Stability.Ritz.GramColumns
import KS.Stability.Ritz.ModeLedgerFinset
open Finset
namespace KS.Stability.RitzGram
open ShotIntBox
/-- Each layer and bin is visited once, including the zero bin. -/
def sumZ (N:ℕ) (f:ℕ→ℕ→ℤ) : ℤ :=
  ((List.range N).map (fun n=>((List.range (n+1)).map (f n)).sum)).sum

def weight (a:Col) (n k:ℕ):ℤ := (box a n k).upper
def allMass (a:Col):ℤ :=sumZ 33 (weight a)
def highMass (a:Col):ℤ :=sumZ 33 (fun n k=>if 10<n then weight a n k else 0)

def lowPair (a c:Col) (j n k m l:ℕ) : ℤ :=
  if n=0 ∨ m=0 then 0 else
    let B:=pairBox (box a n k) (box c m l) n k m l j
    B.mid+B.rad
def part (a c:Col) (j n k:ℕ):ℤ :=sumZ 11 (fun m l=>lowPair a c j n k m l)
def lowPrice (a c:Col) (j:ℕ):ℤ:=sumZ 11 (part a c j)
noncomputable def fee (a c:Col) (j:ℕ):ℝ :=
    (lowPrice a c j:ℝ)/(shotScale:ℝ)+(j.factorial:ℝ)/5^(j+1)*
    ((highMass a*allMass c+allMass a*highMass c:ℤ):ℝ)/(shotScale:ℝ)^2

theorem sumZ_eq (N:ℕ) (f:ℕ→ℕ→ℤ) :
    sumZ N f=∑ n∈range N,∑ k:Fin (n+1),f n k.val := by
  have L (p:ℕ) (g:ℕ→ℤ):((List.range p).map g).sum=∑ i∈range p,g i:=by
    induction p with
    | zero=>simp
    | succ p ih=>simp [List.range_succ,Finset.sum_range_succ,ih]
  simp only [sumZ,L,Fin.sum_univ_eq_sum_range]

theorem low_denom (n:Fin 21) (hn:0<n.val) (k:Fin (n.val+1)) :
    0<(ritzMode n.val k.val).lower := by
  have H : ((List.range 21).all (fun n=>decide (n=0) || (List.range (n+1)).all (fun k=>decide (0<(ritzMode n k).lower))))=true := by decide +kernel
  have X:=List.all_eq_true.mp H n.val (List.mem_range.mpr n.isLt)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at X
  exact of_decide_eq_true (List.all_eq_true.mp (X.resolve_left (Nat.ne_of_gt hn)) k.val (List.mem_range.mpr k.isLt))

end KS.Stability.RitzGram
