import KS.Stability.ShockProfiles.SeriesTrueAllDegrees
import KS.Stability.ShockProfiles.SeriesSpatialModes
open Complex Real Filter
namespace KS.Stability
/-- Remainder used in the actual finite shooting and Ritz sums. All
coefficients belong to the same true ε-recursion. -/
theorem shock_series_true_tail {ε : ℝ} (ep : 0≤ε) (small : ε≤1/100) :
    ∃ r : ℝ,99/100≤r ∧ r≤1 ∧ r^3+ε*r=1 ∧
    let z : ℂ := ⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    ∀ ζ : ℂ, ‖ζ‖≤1/2 → ∀ x : ℝ,0≤x → ∀ m j : ℕ,0<m → (1+(1/(m:ℝ)))^j/5<1 →
    let G := fun i : ℕ => shockSpatialLayer ε z ζ j (m+i-1) x
    Summable G ∧ ‖∑' i,G i‖≤((1.01:ℝ)*(m:ℝ))^j*(1/5:ℝ)^(m-1)/(1-(1+1/(m:ℝ))^j/5) := by
  obtain ⟨r,rl,ru,rt,mass⟩ := shock_series_true_all_degrees ep small
  refine ⟨r,rl,ru,rt,?_⟩
  intro z ζ zp x xp m j mp ratio G
  have rp : 0≤r := by linarith
  have sc := Real.sq_sqrt (show 0≤3*r^2+4*ε by positivity)
  have zn : ‖z‖≤1.01 := by
    have H := Complex.sq_norm z
    change ‖z‖^2=r/2*(r/2)+(Real.sqrt (3*r^2+4*ε)/2)*(Real.sqrt (3*r^2+4*ε)/2) at H
    nlinarith only [H,sc,small,mul_nonneg (sub_nonneg.mpr ru) (show 0≤1+r by linarith),norm_nonneg z]
  apply shock_series_derivative_tail m j mp 1.01 (by norm_num) G _ ratio
  intro i
  let n := m+i-1
  have ns : n+1=m+i := by dsimp only [n];omega
  have nf : (n:ℝ)+1=(m:ℝ)+(i:ℝ) := by exact_mod_cast ns
  have zr : 0≤z.re := by dsimp [z];positivity
  have decay : Real.exp (-(((n:ℝ)+1)*z.re)*x)≤1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (by positivity) zr)) xp)
  apply (shock_series_spatial_mode_bound ε z ζ j n x zn zp).trans
  apply (mul_le_of_le_one_right (mul_nonneg (by dsimp only [shockRowMass];positivity) (by positivity)) decay).trans
  rw [nf,mul_comm]
  exact mul_le_mul_of_nonneg_left (mass n) (by positivity)
end KS.Stability