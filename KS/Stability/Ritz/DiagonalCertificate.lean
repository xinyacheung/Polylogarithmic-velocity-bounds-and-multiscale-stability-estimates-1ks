import KS.Stability.Ritz.ThreeChannels
open Finset
namespace KS.Stability
theorem ritz_pair_floor (a x y : ℝ) :
    0≤|a| *(x^2+y^2)+2*a*x*y := by
  rcases le_or_gt 0 a with h|h
  · rw [abs_of_nonneg h];nlinarith only [mul_nonneg h (sq_nonneg (x+y))]
  · rw [abs_of_neg h];nlinarith only [mul_nonneg (neg_nonneg.mpr h.le) (sq_nonneg (x-y))]
theorem ritz_diag_three (S : RitzMat) (sy : ∀ i j,S i j=S j i)
    (a : |S 0 1|+|S 0 2|≤S 0 0) (b : |S 0 1|+|S 1 2|≤S 1 1)
    (c : |S 0 2|+|S 1 2|≤S 2 2) (x : RitzVec) : 0≤ritzB S x x := by
  have P:=ritz_pair_floor (S 0 1) (x 0) (x 1)
  have Q:=ritz_pair_floor (S 0 2) (x 0) (x 2)
  have R:=ritz_pair_floor (S 1 2) (x 1) (x 2)
  simp only [ritzB,Fin.sum_univ_three]
  rw [sy 1 0,sy 2 0,sy 2 1]
  nlinarith only [P,Q,R,mul_le_mul_of_nonneg_right a (sq_nonneg (x 0)),
    mul_le_mul_of_nonneg_right b (sq_nonneg (x 1)),mul_le_mul_of_nonneg_right c (sq_nonneg (x 2))]
theorem ritz_check_square (S T : RitzMat) (u v : RitzVec) (d : ℝ)
    (sy : ∀ i j,S i j=S j i) (ty : ∀ i j,T i j=T j i) :
    let r:=fun i=>u i-∑ j,S j i*v j
    let p:=d-ritzB S v v
    let E:=fun i j=>p*(T i j-S i j)-r i*r j
    |E 0 1|+|E 0 2|≤E 0 0 → |E 0 1|+|E 1 2|≤E 1 1 → |E 0 2|+|E 1 2|≤E 2 2 →
    ∀ x,(ritzDot u x-ritzB S v x)^2≤p*(ritzB T x x-ritzB S x x) := by
  intro r p E a b c x
  have symE (i j : Fin 3) : E i j=E j i := by dsimp [E];rw [ty i j,sy i j];ring
  have H:=ritz_diag_three E symE a b c x
  have dot : ritzDot r x=ritzDot u x-ritzB S v x := by
    unfold ritzDot ritzB;rw [sum_comm (f:=fun i j=>S i j*v i*x j)]
    simp only [r,sub_mul,sum_sub_distrib,sum_mul]
  have eq : ritzB E x x=p*(ritzB T x x-ritzB S x x)-(ritzDot r x)^2 := by
    unfold ritzB ritzDot
    simp only [pow_two,sum_mul,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;dsimp only [E];ring
  rw [eq,dot] at H;linarith

end KS.Stability