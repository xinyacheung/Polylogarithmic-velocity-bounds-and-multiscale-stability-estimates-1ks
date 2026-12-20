import KS.Stability.Ritz.BackwardSweep
open Finset
namespace KS.Stability
abbrev RitzVec := Fin 3→ℝ
abbrev RitzMat := Fin 3→Fin 3→ℝ
noncomputable def ritzDot (a b : RitzVec) := ∑ i,a i*b i
noncomputable def ritzB (S : RitzMat) (x y : RitzVec) :=
  ∑ i,∑ j,S i j*x i*y j
theorem ritz_update (S : RitzMat) (x v : RitzVec) (f : ℝ)
    (sym : ∀ i j,S i j=S j i) :
    let y:=fun i=>x i+f*v i
    ritzB S y y=ritzB S x x+2*f*ritzB S v x+f^2*ritzB S v v := by
  intro y
  have swap : ritzB S x v=ritzB S v x := by
    unfold ritzB;rw [sum_comm]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    rw [sym j i];ring
  have H : ritzB S y y=ritzB S x x+f*ritzB S v x+f*ritzB S x v+f^2*ritzB S v v := by
    unfold ritzB
    simp only [mul_sum,←sum_add_distrib]
    apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;dsimp [y];ring
  rw [swap] at H;linarith
/-- A rank-three lower triangle, including the affine Schur rank refund,
can be checked by one backward row update for each actual cell. -/
theorem ritz_three_channel_price (N : ℕ) (u v : ℕ→RitzVec) (d f : ℕ→ℝ)
    (m : ℕ→RitzVec) (S : ℕ→RitzMat)
    (initial : m 0=0) (terminal : S N=0)
    (sym : ∀ i<N,∀ a b,S (i+1) a b=S (i+1) b a)
    (advance : ∀ i<N,∀ a,m (i+1) a=m i a+f i*v i a)
    (piv : ∀ i<N,0<d i-ritzB (S (i+1)) (v i) (v i))
    (certificate : ∀ i<N,∀ x : RitzVec,
      (ritzDot (u i) x-ritzB (S (i+1)) (v i) x)^2≤
        (d i-ritzB (S (i+1)) (v i) (v i))*(ritzB (S i) x x-ritzB (S (i+1)) x x)) :
    0≤∑ i∈range N,(d i*(f i)^2+2*f i*ritzDot (u i) (m i)) := by
  let W:=fun i=>ritzB (S i) (m i) (m i)
  apply shock_ritz_sweep N _ W
  · simp [W,initial,ritzB]
  · simp [W,terminal,ritzB]
  · intro i hi
    have H:=ritz_update (S (i+1)) (m i) (v i) (f i) (sym i hi)
    have E : m (i+1)=fun a=>m i a+f i*v i a := funext (advance i hi)
    change -ritzB (S i) (m i) (m i)≤_-ritzB (S (i+1)) (m (i+1)) (m (i+1))
    rw [E,H]
    have K:=shock_ritz_pivot (v:=f i) (P:=0) (piv i hi) (certificate i hi (m i))
      (show (d i-ritzB (S (i+1)) (v i) (v i))*(f i)^2+
          2*f i*(ritzDot (u i) (m i)-ritzB (S (i+1)) (v i) (m i))-ritzB (S (i+1)) (m i) (m i)≤
        (d i*(f i)^2+2*f i*ritzDot (u i) (m i)-
          (ritzB (S (i+1)) (m i) (m i)+2*f i*ritzB (S (i+1)) (v i) (m i)+(f i)^2*ritzB (S (i+1)) (v i) (v i)))-0 by ring_nf; exact le_rfl)
    simpa using K

end KS.Stability
