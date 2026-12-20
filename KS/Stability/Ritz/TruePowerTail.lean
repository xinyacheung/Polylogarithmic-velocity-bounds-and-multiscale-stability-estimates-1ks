import KS.Stability.Ritz.TruePowerMass
import KS.Stability.Ritz.TrueModeCaps
import KS.Stability.Ritz.PowerJets
open Finset
namespace KS.Stability
theorem ritz_true_power_tail (ε : ℝ) (z ζ : ℂ) (zp : 0≤z.re) (zcap : ‖z‖≤101/100) (cap : ‖ζ‖≤1/2)
    (bound : ∀ n,shockRowMass (shockCoefficients ε z) n≤(1/5:ℝ)^n)
    (p j : ℕ) (hj : j≤4) (x : ℝ) (hx : 0≤x) :
    let l:=RitzMode.powerLayer (ritzTrueLayer ε z ζ) p
    let tail:=fun k=>‖RitzMode.value (l (k+33)) x j‖
    Summable tail ∧ ∑' k,tail k ≤ 21^p*((101/100:ℝ)*33)^j/4^33*Real.exp (-33*z.re*x) := by
  intro l tail
  let a:=fun n=>(4:ℝ)^n*RitzMode.mass (l n)
  obtain ⟨nn,sa,total⟩:=ritz_true_power_mass ε z ζ cap bound p
  let c:=(33:ℝ)^j/4^33*Real.exp (-33*z.re*x)
  let t:=fun k : ℕ=>a (k+33)*(((k+33:ℕ):ℝ)^j/4^(k+33))*Real.exp (-((k+33:ℕ):ℝ)*z.re*x)
  obtain ⟨S,P⟩:=ritz_power_tail (a:=a) nn sa total hx zp j hj
  change Summable t at S
  change ∑' k,t k≤(21:ℝ)^p*c at P
  have B (k : ℕ) : tail k≤(101/100:ℝ)^j*t k := by
    have H:=RitzMode.good_power _ (ritz_true_mode_good ε z ζ zcap) p (k+33)
    apply (RitzMode.bound_value _ H j x).trans_eq
    dsimp only [t,a,l];rw [mul_pow];field_simp
  have HS:=S.mul_left ((101/100:ℝ)^j)
  have T:=Summable.of_nonneg_of_le (fun k=>norm_nonneg _) B HS
  refine ⟨T,(T.tsum_le_tsum B HS).trans ?_⟩
  rw [tsum_mul_left]
  apply (mul_le_mul_of_nonneg_left P (by positivity : 0≤(101/100:ℝ)^j)).trans_eq
  dsimp only [c];rw [mul_pow];ring

end KS.Stability
