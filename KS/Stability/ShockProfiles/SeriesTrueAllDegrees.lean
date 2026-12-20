import KS.Stability.ShockProfiles.SeriesFiniteDivisors
import KS.Stability.ShockProfiles.SeriesQuadraticRow
open Complex Finset
namespace KS.Stability
/-- Uniform in the true KS diffusion parameter. The actual recursion,
including the three low degree layers, has the full geometric majorant
with no external interval or finite-dimensional assumptions. -/
theorem shock_series_true_all_degrees {ε : ℝ} (ep : 0≤ε) (e1 : ε≤1/100) :
    ∃ r : ℝ,99/100≤r ∧ r≤1 ∧ r^3+ε*r=1 ∧
      let z : ℂ := ⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
      ∀ n : ℕ,shockRowMass (shockCoefficients ε z) n≤(1/5:ℝ)^n := by
  obtain ⟨r,rl,ru,root,large⟩ := reverse_joint_stable_mode_denominators ep e1
  refine ⟨r,rl,ru,root,?_⟩
  intro z
  let A := shockRowMass (shockCoefficients ε z)
  have nn (n : ℕ) : 0≤A n := by dsimp only [A,shockRowMass];positivity
  obtain ⟨q₂,q₃,q₄⟩ := shock_series_finite_divisors ep rl root
  obtain ⟨h0,h1⟩ := shock_series_quadratic_row ε z q₂
  change A 0=1 at h0
  change A 1≤1/5 at h1
  have two := shock_series_actual_mass_step ε z 2 (by decide) (fun k => by norm_num;exact q₃ k)
  have three := shock_series_actual_mass_step ε z 3 (by decide) (fun k => by norm_num;exact q₄ k)
  change 5*((2:ℕ):ℝ)*A 2≤∑ j∈range 2,A j*A (2-1-j) at two
  change 5*((3:ℕ):ℝ)*A 3≤∑ j∈range 3,A j*A (3-1-j) at three
  norm_num [Finset.sum_range_succ,h0] at two three
  have a2 : A 2≤(1/5:ℝ)^2 := by nlinarith only [two,h1]
  have a3 : A 3≤(1/5:ℝ)^3 := by nlinarith only [three,a2,pow_le_pow_left₀ (nn 1) h1 2]
  apply shock_series_actual_recursion
  · intro n hn
    interval_cases n <;> first | exact a3 | exact a2 | simpa [A] using h1 | simpa only [pow_zero] using h0.le
  · intro n hn k
    have kn : k.val≤n+1 := by have := k.isLt;omega
    have sz : k.val+(n+1-k.val)=n+1 := by omega
    have H := large k.val (n+1-k.val) (by omega)
    rw [sz,Nat.cast_add,Nat.cast_one] at H
    change 5*(n:ℝ)≤‖shockDen ε z n k‖
    change 5*((n:ℝ)+1)-5≤‖shockDen ε z n k‖ at H
    linarith only [H]

end KS.Stability