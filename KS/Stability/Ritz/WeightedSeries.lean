import KS.Stability.ShockProfiles.SeriesTrueAllDegrees
open Finset
namespace KS.Stability
/-- The factor 21 in every power-tail bound includes the nonzero
far-field constant as well as all shooting coefficients. -/
theorem shock_ritz_weighted_series {ε : ℝ} {z : ℂ}
    (mass : ∀ n,shockRowMass (shockCoefficients ε z) n≤(1/5:ℝ)^n) :
    let a:=fun n=>4^(n+1)*shockRowMass (shockCoefficients ε z) n
    Summable a ∧ 1+∑' n,a n≤21 := by
  intro a
  let g:=fun n:ℕ=>(4:ℝ)*(4/5:ℝ)^n
  have H:=hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤4/5) (by norm_num)
  have G:=H.mul_left (4:ℝ)
  have nn (n : ℕ) : 0≤a n := by dsimp [a,shockRowMass];positivity
  have le (n : ℕ) : a n≤g n := by
    apply (mul_le_mul_of_nonneg_left (mass n) (show (0:ℝ)≤4^(n+1) by positivity)).trans_eq
    dsimp [g];rw [show (4/5:ℝ)=4*(1/5) by ring,mul_pow,pow_succ];ring
  have S:=Summable.of_nonneg_of_le nn le G.summable
  refine ⟨S,?_⟩
  have L:=S.tsum_le_tsum le G.summable
  change _≤∑' n,g n at L
  have eq : ∑' n,g n=20 := by simpa [g] using (G.tsum_eq.trans (by norm_num))
  rw [eq] at L;linarith
/-- At x≥0 each mode of degree k has the true damping
exp(-k Re(z) x). The polynomial weight k^j decreases after division
by 4^k when k≥33 and j≤4. -/
theorem shock_ritz_tail_ratio {j : ℕ} (hj : j≤4) {n : ℕ} (hn : 33≤n) :
    ((n:ℝ)+1)^j / 4^(n+1) ≤ (n:ℝ)^j / 4^n := by
  have pp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have h : (n:ℝ)+1≤(34/33)*(n:ℝ) := by
    have : (33:ℝ)≤n := by exact_mod_cast hn
    linarith
  have B:=pow_le_pow_left₀ (show (0:ℝ)≤n+1 by positivity) h j
  rw [mul_pow] at B
  have C : (34/33:ℝ)^j≤4 := by interval_cases j <;> norm_num
  have T:=B.trans (mul_le_mul_of_nonneg_right C (pow_nonneg pp.le j))
  rw [pow_succ (4:ℝ)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right T (show (0:ℝ)≤4^n by positivity)]


end KS.Stability