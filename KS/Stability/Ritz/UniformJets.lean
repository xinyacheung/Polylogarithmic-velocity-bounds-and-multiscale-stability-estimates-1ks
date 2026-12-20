import KS.Stability.Ritz.ModeDerivatives
import KS.Stability.Ritz.TrueModeCaps
import KS.Stability.Ritz.TruePowerMass
open Set Complex
namespace KS.Stability
theorem ritz_uniform_power_jets (ε : ℝ) (z ζ : ℂ) (zp : 0≤z.re) (z1 : z.re≤1)
    (zcap : ‖z‖≤101/100) (cap : ‖ζ‖≤1/2)
    (bound : ∀ n,shockRowMass (shockCoefficients ε z) n≤(1/5:ℝ)^n) (p : ℕ) :
    let l:=RitzMode.powerLayer (ritzTrueLayer ε z ζ) p
    ∀ j : ℕ,∀ x∈Ioi (-Real.log 2), Summable (fun n=>‖RitzMode.value (l n) x j‖) ∧
      HasDerivAt (fun y=>∑' n,RitzMode.value (l n) y j) (∑' n,RitzMode.value (l n) x (j+1)) x := by
  intro l
  let a:=fun n=>(4:ℝ)^n*RitzMode.mass (l n)
  obtain ⟨nn,sa,_⟩:=ritz_true_power_mass ε z ζ cap bound p
  let b:=fun (j n : ℕ)=>(n:ℝ)^j*(1/2:ℝ)^n
  have sb (j : ℕ) : Summable (b j) := summable_pow_mul_geometric_of_norm_lt_one j (r:=1/2) (by norm_num)
  let C:=fun j : ℕ=>(101/100:ℝ)^j*∑' n,b j n
  let fee:=fun (j n : ℕ)=>a n*C j
  have fees (j : ℕ) : Summable (fee j) := sa.mul_right (C j)
  have pay (j n : ℕ) (x : ℝ) (hx : x∈Ioi (-Real.log 2)) : ‖RitzMode.value (l n) x j‖≤fee j n := by
    have H:=RitzMode.good_power _ (ritz_true_mode_good ε z ζ zcap) p n
    apply (RitzMode.bound_value _ H j x).trans
    have y : -z.re*x≤Real.log 2 := by
      rcases le_or_gt 0 x with q|q
      · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr zp) q).trans (Real.log_nonneg (by norm_num))
      · nlinarith only [mul_le_mul_of_nonneg_right z1 (neg_nonneg.mpr q.le),show -Real.log 2<x from hx]
    have ex : Real.exp (-(n:ℝ)*z.re*x)≤(2:ℝ)^n := by
      rw [show -(n:ℝ)*z.re*x=(n:ℝ)*(-z.re*x) by ring,Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le ((Real.exp_le_exp.mpr y).trans_eq (Real.exp_log (by norm_num))) n
    have term : b j n≤∑' i,b j i := (sb j).le_tsum n (fun k _=>by dsimp [b];positivity)
    have pos : 0≤RitzMode.mass (l n) := nonneg_of_mul_nonneg_right (nn n) (by positivity : 0<(4:ℝ)^n)
    apply (mul_le_mul_of_nonneg_left ex (mul_nonneg pos (by positivity))).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left term (by positivity : 0≤(101/100:ℝ)^j)) (nn n))
    have W : (4:ℝ)^n*(1/2:ℝ)^n=2^n := by rw [←mul_pow];norm_num
    apply le_of_eq
    dsimp only [b,a,l];rw [mul_pow]
    linear_combination -(RitzMode.mass (RitzMode.powerLayer (ritzTrueLayer ε z ζ) p n)*(101/100:ℝ)^j*(n:ℝ)^j)*W
  have sums (j : ℕ) (x : ℝ) (hx : x∈Ioi (-Real.log 2)) := Summable.of_nonneg_of_le (fun n=>norm_nonneg _) (fun n=>pay j n x hx) (fees j)
  intro j x hx
  exact ⟨sums j x hx,hasDerivAt_tsum_of_isPreconnected (fees (j+1)) isOpen_Ioi isPreconnected_Ioi (fun n y _=>RitzMode.value_deriv (l n) j y) (pay (j+1)) hx (sums j x hx).of_norm hx⟩

end KS.Stability
