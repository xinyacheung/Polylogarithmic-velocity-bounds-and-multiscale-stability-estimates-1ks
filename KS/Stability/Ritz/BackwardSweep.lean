import KS.Stability.Reverse.JointContinuumRitzPayment
open Finset
namespace KS.Stability
/-- Completing the square for a finite-rank off-diagonal kernel.
The tail potential B and the column paired with the current prefix
may be arbitrary real quantities. Floating-point factorizations are
not part of this implication. -/
theorem shock_ritz_pivot {p v e S₀ S₁ P Q : ℝ} (pos : 0<p)
    (pay : e^2≤p*(S₀-S₁))
    (localBound : p*v^2+2*v*e-S₁≤Q-P) : P-S₀≤Q := by
  have H:=add_le_add (show 0≤(p*v+e)^2 from sq_nonneg _) pay
  have D:=mul_le_mul_of_nonneg_left localBound pos.le
  apply (mul_le_mul_iff_right₀ pos).mp
  nlinarith only [H,D,sq_nonneg (p*v+e),pay]
/-- A backward sweep with a fixed-dimensional prefix certifies the
entire quadratic form in one pass, without taking any dense matrix power. -/
theorem shock_ritz_sweep (N : ℕ) (Q W : ℕ→ℝ) (start : W 0=0)
    (finish : W N=0)
    (step : ∀ i<N, -W i≤Q i-W (i+1)) :
    0≤∑ i∈range N,Q i := by
  have accum (k : ℕ) (hk : k≤N) : W k≤∑ i∈range k,Q i := by
    induction k with
    | zero => simp [start]
    | succ k ih =>
      rw [sum_range_succ]
      linarith only [ih (by omega),step k (by omega)]
  simpa [finish] using accum N le_rfl
end KS.Stability