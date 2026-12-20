import KS.Stability.ShockProfiles.SeriesActualRecursion
import KS.Stability.ShockProfiles.SeriesDerivativeTail
open Complex Finset
namespace KS.Stability
/-- The j-th spatial jet of one true homogeneous shooting layer. -/
noncomputable def shockSpatialLayer (ε : ℝ) (z ζ : ℂ) (j n : ℕ) (x : ℝ) : ℂ :=
  ∑ k : Fin (n+2),let b := shockMode z n k
                  shockCoefficients ε z n k*ζ^k.val*(star ζ)^(n+1-k.val)*(-b)^j*Complex.exp (-b*(x:ℂ))

theorem shock_series_spatial_mode_bound (ε : ℝ) (z ζ : ℂ) (j n : ℕ) (x : ℝ)
    (cap : ‖z‖≤1.01) (initial : ‖ζ‖≤1/2) :
    ‖shockSpatialLayer ε z ζ j n x‖≤
      shockRowMass (shockCoefficients ε z) n*(1.01*((n:ℝ)+1))^j*
        Real.exp (-(((n:ℝ)+1)*z.re)*x) := by
  let c := shockCoefficients ε z
  let g := Real.exp (-(((n:ℝ)+1)*z.re)*x)
  have gp : 0≤g := (Real.exp_pos _).le
  apply (norm_sum_le ..).trans
  change _ ≤ ((∑ k,‖c n k‖)*(1/2:ℝ)^(n+1))*(1.01*((n:ℝ)+1))^j*g
  simp only [sum_mul]
  apply sum_le_sum;intro k _
  have K : k.val≤n+1 := by have := k.isLt;omega
  have a : ((k.val:ℕ):ℝ)+(n+1-k.val:ℕ)=(n:ℝ)+1 := by push_cast [Nat.cast_sub K];ring
  let b := shockMode z n k
  have br : b.re=((n:ℝ)+1)*z.re := by
    dsimp only [b,shockMode]
    simp [Complex.mul_re];nlinarith only [congrArg (fun u : ℝ=>u*z.re) a]
  have bn : ‖b‖≤1.01*((n:ℝ)+1) := by
    apply (norm_add_le ..).trans
    simp only [norm_mul,Complex.norm_natCast,norm_star]
    rw [←a]
    nlinarith only [mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg k.val : (0:ℝ)≤k.val),
      mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg (n+1-k.val) : (0:ℝ)≤(n+1-k.val:ℕ))]
  have ee : ‖Complex.exp (-b*(x:ℂ))‖=g := by rw [Complex.norm_exp];congr 1;simp [Complex.mul_re,br]
  have powz := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) initial k.val)
    (pow_le_pow_left₀ (norm_nonneg _) initial (n+1-k.val)) (pow_nonneg (norm_nonneg _) _) (by positivity)
  rw [←pow_add (1/2:ℝ),show k.val+(n+1-k.val)=n+1 by omega] at powz
  change ‖c n k*ζ^k.val*(star ζ)^(n+1-k.val)*(-b)^j*Complex.exp (-b*(x:ℂ))‖≤_
  simp only [norm_mul,norm_pow,norm_neg,norm_star,ee]
  apply mul_le_mul_of_nonneg_right _ gp
  apply mul_le_mul _ (pow_le_pow_left₀ (norm_nonneg _) bn j) (by positivity) (by positivity)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left powz (norm_nonneg (c n k))

end KS.Stability