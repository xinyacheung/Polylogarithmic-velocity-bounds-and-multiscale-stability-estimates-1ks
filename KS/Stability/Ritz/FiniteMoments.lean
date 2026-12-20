import KS.Stability.Ritz.FinitePotential
import KS.Stability.Ritz.FiniteTailMode
open Complex Finset Set MeasureTheory
namespace KS.Stability
noncomputable def ritzTailCoeffs (z : ℂ) (A : RitzCoeffs) (j n k : ℕ) :=
  if n=0 then 0 else A n k*(j.factorial:ℂ)/ritzRate z n k^(j+1)
theorem ritz_finite_tail {z : ℂ} (zp : 0<z.re) (A : RitzCoeffs) (a0 : A 0 0=0) (j : ℕ) (x : ℝ) :
    (∫ y in Ioi x,((y-x:ℝ):ℂ)^j*ritzFiniteEval z A y)=ritzFiniteEval z (ritzTailCoeffs z A j) x := by
  let f:=fun (n : ℕ) (k : Fin (n+1)) (y : ℝ)=>((y-x:ℝ):ℂ)^j*(A n k.val*Complex.exp (-ritzRate z n k.val*y))
  have I (n : ℕ) (k : Fin (n+1)) : IntegrableOn (f n k) (Ioi x) := by
    by_cases zero : n=0
    · subst n;have K : k.val=0 := by omega
      simp [f,a0]
    · have R : 0<(ritzRate z n k.val).re := by rw [ritz_bin_rate_real _ (by have := k.isLt;omega)];positivity
      apply ((ritz_shifted_integrable R x j).const_mul (A n k.val)).congr
      filter_upwards with y
      dsimp [f];ring
  have E (y : ℝ) : ((y-x:ℝ):ℂ)^j*ritzFiniteEval z A y=∑ n∈range 33,∑ k : Fin (n+1),f n k y := by simp [ritzFiniteEval,mul_sum,f]
  simp_rw [E];rw [integral_finsetSum]
  · apply sum_congr rfl;intro n _;rw [integral_finsetSum _ (fun k _=>I n k)]
    apply sum_congr rfl;intro k _
    by_cases zero : n=0
    · subst n;have K : k.val=0 := by omega
      simp [f,a0,ritzTailCoeffs]
    · simp only [ritzTailCoeffs,ite_eq_right zero]
      exact ritz_tail_mode zp (Nat.pos_of_ne_zero zero) (by have := k.isLt;omega) (A n k.val) j x
  · intro n _;exact integrable_finsetSum _ (fun k _=>I n k)
end KS.Stability
