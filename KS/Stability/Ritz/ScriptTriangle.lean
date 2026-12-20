import KS.Stability.Ritz.FiniteGalerkin
open Finset
namespace KS.Stability
/-- The measured all-pairs form used by the continuous Galerkin proof
equals exactly the lower-triangle accumulation in the finite certificate. -/
theorem shock_ritz_script_triangle (N:ℕ) (X Y Z grid mid u:ℕ→ℝ):
    let off:=fun l r:ℕ=>X r+(grid r-mid l)*Y r
    let M:=fun i j:ℕ=>if i < j then off i j else if j < i then off j i else Z i
    (∑ i∈range N,∑ j∈range N,u i*u j*M i j)=
    (∑ i∈range N,Z i*(u i)^2)+2*(∑ i∈range N,∑ j∈range i,(X i+(grid i-mid j)*Y i)*u i*u j):=by
  intro off M
  let G:=fun i j:ℕ=>u i*u j*M i j
  have swap (i j:ℕ):G i j=G j i:=by
    rcases lt_trichotomy i j with ij|ij|ji
    · simp [G,M,ij,not_lt.mpr ij.le,mul_comm (u i) (u j)]
    · rw [ij]
    · simp [G,M,ji,not_lt.mpr ji.le,mul_comm (u i) (u j)]
  have sum (n:ℕ):(∑ i∈range n,∑ j∈range n,G i j)=(∑ i∈range n,G i i)+2*(∑ i∈range n,∑ j∈range i,G i j):=by
    induction n with
    | zero=>simp
    | succ n ih=>
      have B:(∑ i∈range n,G i n)=∑ j∈range n,G n j:=Finset.sum_congr rfl (fun j _=>swap _ _)
      simp only [sum_range_succ,sum_add_distrib,ih,B];ring
  change (∑ i∈range N,∑ j∈range N,G i j)=_;rw [sum]
  have diag (i:ℕ):G i i=Z i*(u i)^2:=by dsimp only [G,M];simp only [lt_irrefl,ite_false];ring
  simp_rw [diag]
  congr 2;apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j hj
  have ji:=Finset.mem_range.mp hj
  simp only [G,M,off,ite_eq_right (not_lt.mpr ji.le),ite_eq_left ji];ring
end KS.Stability
