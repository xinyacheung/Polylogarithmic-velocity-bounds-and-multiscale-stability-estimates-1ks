import KS.Stability.ShockProfiles.SeriesSpatialModes
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
open Complex Finset Set Filter
namespace KS.Stability
theorem shock_series_layer_deriv (ε : ℝ) (z ζ : ℂ) (j n : ℕ) (x : ℝ) :
    HasDerivAt (shockSpatialLayer ε z ζ j n) (shockSpatialLayer ε z ζ (j+1) n x) x := by
  apply HasDerivAt.fun_sum
  intro k _
  let b := shockMode z n k
  let a := shockCoefficients ε z n k*ζ^k.val*(star ζ)^(n+1-k.val)
  have hc : HasDerivAt (fun y : ℂ => Complex.exp (-b*y)) (Complex.exp (-b*(x:ℂ))*(-b)) (x:ℂ) := by
    simpa only [id_eq,mul_one] using! (((hasDerivAt_id (x:ℂ)).const_mul (-b)).cexp)
  apply (hc.comp_ofReal.const_mul (a*(-b)^j)).congr_deriv
  dsimp only [a,b];rw [pow_succ];ring

/-- An open collar of x=0 is included, so the shooting boundary jets
are derivatives of the same normally convergent series as the tail. -/
theorem shock_series_smooth_jets (ε : ℝ) (z ζ : ℂ) (zp : 0≤z.re) (z1 : z.re≤1)
    (cap : ‖z‖≤1.01) (initial : ‖ζ‖≤1/2)
    (mass : ∀ n,shockRowMass (shockCoefficients ε z) n≤(1/5:ℝ)^n) :
    ∀ j : ℕ,∀ x∈Ioi (-Real.log 2), Summable (fun n => shockSpatialLayer ε z ζ j n x) ∧
      HasDerivAt (fun y=>∑' n,shockSpatialLayer ε z ζ j n y)
        (∑' n,shockSpatialLayer ε z ζ (j+1) n x) x := by
  let fee := fun j n : ℕ => (2*1.01^j)*(((n:ℝ)+1)^j*(2/5:ℝ)^n)
  have fees (j : ℕ) : Summable (fee j) := by
    have H := summable_pow_mul_geometric_of_norm_lt_one j (r:=(2/5:ℝ)) (by norm_num)
    have G := (summable_nat_add_iff 1).mpr H
    have D := G.mul_left ((2*(1.01:ℝ)^j)*(5/2))
    apply D.congr
    intro n;dsimp only [fee];push_cast;rw [pow_succ];ring
  have pay (j n : ℕ) (x : ℝ) (hx : x∈Ioi (-Real.log 2)) : ‖shockSpatialLayer ε z ζ j n x‖≤fee j n := by
    have y : -z.re*x≤Real.log 2 := by
      change -Real.log 2<x at hx
      rcases le_or_gt 0 x with q|q
      · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr zp) q).trans (Real.log_nonneg (by norm_num))
      · nlinarith only [mul_le_mul_of_nonneg_right z1 (neg_nonneg.mpr q.le),hx]
    have e : Real.exp (-(((n:ℝ)+1)*z.re)*x)≤(2:ℝ)^(n+1) := by
      rw [show -(((n:ℝ)+1)*z.re)*x=((n+1:ℕ):ℝ)*(-z.re*x) by push_cast;ring,Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le ((Real.exp_le_exp.mpr y).trans_eq (Real.exp_log (by norm_num))) _
    apply (shock_series_spatial_mode_bound ε z ζ j n x cap initial).trans
    apply (mul_le_mul (mul_le_mul_of_nonneg_right (mass n) (by positivity)) e (Real.exp_pos _).le (by positivity)).trans_eq
    dsimp only [fee]
    rw [mul_pow,pow_succ,show (2/5:ℝ)=(1/5:ℝ)*2 by ring,mul_pow]
    ring
  have sums (j : ℕ) (x : ℝ) (hx : x∈Ioi (-Real.log 2)) := Summable.of_norm_bounded (fees j) (fun n=>pay j n x hx)
  intro j x hx
  exact ⟨sums j x hx,hasDerivAt_tsum_of_isPreconnected (fees (j+1)) isOpen_Ioi isPreconnected_Ioi
    (fun n y _=>shock_series_layer_deriv ε z ζ j n y) (pay (j+1)) hx (sums j x hx) hx⟩


end KS.Stability