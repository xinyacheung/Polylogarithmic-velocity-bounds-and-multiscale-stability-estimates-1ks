import KS.Stability.SeparatedScales.PolylogPathReplacement
open Finset
namespace KS.Stability
/-- The quadratic comparison remainder disappears by equal subdivisions.
No differentiability or uniqueness of a terminal minimizing foot is needed. -/
theorem polylog_path_linear_modulus (F : ℝ→ℝ) (K h : ℝ) (hp : 0<h)
    (bound : ∀ x y,F y-F x≤K*|y-x|+(y-x)^2/(2*h)) :
    ∀ x y,|F y-F x|≤K*|y-x| := by
  have up (x y : ℝ) : F y-F x≤K*|y-x| := by
    by_contra! strict
    let gap := F y-F x-K*|y-x|
    have gp : 0<gap := sub_pos.mpr strict
    obtain ⟨n,large⟩ := exists_nat_gt ((y-x)^2/(2*h*gap))
    have np : 0<(n:ℝ) := (div_nonneg (sq_nonneg _) (by positivity)).trans_lt large
    let d := (y-x)/(n:ℝ)
    let X := fun j : ℕ => x+(j:ℝ)*d
    have X0 : X 0=x := by simp [X]
    have Xn : X n=y := by dsimp [X,d]; field_simp; ring
    have step (i : ℕ) : X (i+1)-X i=d := by dsimp [X]; push_cast; ring
    have sum := Finset.sum_le_sum (s:=Finset.Ico 0 n) (fun i _ => bound (X i) (X (i+1)))
    simp only [step,Finset.sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.sub_zero] at sum
    rw [polylog_path_telescope (fun j => F (X j)) (Nat.zero_le n),X0,Xn] at sum
    have absd : (n:ℝ)*|d|=|y-x| := by dsimp [d]; rw [abs_div,abs_of_pos np]; field_simp
    have d2 : (n:ℝ)*d^2/(2*h)<gap := by
      have H := (div_lt_iff₀ (show 0<2*h*gap by positivity)).mp large
      rw [show (n:ℝ)*d^2/(2*h)=(y-x)^2/(2*h*n) by dsimp [d]; field_simp]
      apply (div_lt_iff₀ (by positivity)).2
      nlinarith only [H]
    rw [show (n:ℝ)*(K*|d|+d^2/(2*h))=K*((n:ℝ)*|d|)+(n:ℝ)*d^2/(2*h) by ring,absd] at sum
    dsimp only [gap] at d2
    linarith only [sum,d2]
  intro x y
  have A := up x y
  have B := up y x
  rw [abs_sub_comm x y] at B
  exact abs_le.mpr ⟨by linarith,A⟩

end KS.Stability