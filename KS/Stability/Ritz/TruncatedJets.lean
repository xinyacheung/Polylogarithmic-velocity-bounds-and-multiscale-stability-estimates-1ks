import KS.Stability.Ritz.PhysicalPowerJets
import KS.Stability.Ritz.TruePowerTail
open Finset Set Complex
namespace KS.Stability
theorem ritz_truncated_physical_jets (ε : ℝ) (z ζ : ℂ) (zp : 0≤z.re) (z1 : z.re≤1)
    (zcap : ‖z‖≤101/100) (cap : ‖ζ‖≤1/2)
    (bound : ∀ n,shockRowMass (shockCoefficients ε z) n≤(1/5:ℝ)^n)
    (p j : ℕ) (hj : j≤4) (x : ℝ) (hx : 0≤x) :
    let l:=RitzMode.powerLayer (ritzTrueLayer ε z ζ) p
    let P:=fun y : ℝ=>(-1+(∑' n,shockSpatialLayer ε z ζ 0 n y).re)^p
    |iteratedDeriv j P x-(∑ n∈range 33,RitzMode.value (l n) x j).re| ≤
      21^p*((101/100:ℝ)*33)^j/4^33*Real.exp (-33*z.re*x) := by
  intro l P
  have inside : x∈Ioi (-Real.log 2) := (neg_neg_of_pos (Real.log_pos (by norm_num))).trans_le hx
  have eq:=ritz_physical_power_jets ε z ζ zp z1 zcap cap bound p j x inside
  rw [eq]
  let f:=fun n=>RitzMode.value (l n) x j
  have H:=ritz_uniform_power_jets ε z ζ zp z1 zcap cap bound p j x inside
  have S : Summable f := H.1.of_norm
  have tail:=ritz_true_power_tail ε z ζ zp zcap cap bound p j hj x hx
  have F:=S.sum_add_tsum_nat_add 33
  change |(∑' n,f n).re-(∑ n∈range 33,f n).re|≤_
  rw [←F,Complex.add_re,add_sub_cancel_left]
  exact ((Complex.abs_re_le_norm _).trans (norm_tsum_le_tsum_norm tail.1)).trans tail.2
end KS.Stability
