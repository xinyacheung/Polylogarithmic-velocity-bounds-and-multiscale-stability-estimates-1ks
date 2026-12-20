import KS.Stability.Ritz.BinnedPowers
import KS.Stability.Ritz.PotentialTruncation
open Finset Complex
namespace KS.Stability
abbrev RitzCoeffs := ℕ→ℕ→ℂ
noncomputable def ritzFiniteEval (z : ℂ) (a : RitzCoeffs) (x : ℝ) :=
  ∑ n∈range 33,∑ k : Fin (n+1),a n k.val*Complex.exp (-ritzRate z n k.val*x)
noncomputable def ritzJetCoeffs (ε : ℝ) (z ζ : ℂ) (p j : ℕ) (n k : ℕ) :=
  ritzBinPower (ritzSeriesEntry ε z ζ) p n k*(-ritzRate z n k)^j
theorem ritz_finite_jet_eval (ε : ℝ) (z ζ : ℂ) (p j : ℕ) (x : ℝ) :
    ritzFiniteEval z (ritzJetCoeffs ε z ζ p j) x=
    ∑ n∈range 33,RitzMode.value (RitzMode.powerLayer (ritzTrueLayer ε z ζ) p n) x j := by
  apply sum_congr rfl;intro n _
  exact ritz_bin_power_value ε z ζ p n j x
noncomputable def ritzPotentialModes (ε : ℝ) (z ζ : ℂ) (n k : ℕ) :=
  let f:=fun p j=>ritzJetCoeffs ε z ζ p j n k;
  -(3/40:ℂ)*f 4 4-f 1 1/2+(3/40:ℂ)*f 5 1-(3/40:ℂ)*ε*f 4 2
noncomputable def ritzSecondModes (ε : ℝ) (z ζ : ℂ) (n k : ℕ) := (3/10:ℂ)*ritzJetCoeffs ε z ζ 4 2 n k
theorem ritz_finite_form_eval (ε : ℝ) (z ζ : ℂ) (x : ℝ) :
    let F:=fun p j=>ritzFiniteEval z (ritzJetCoeffs ε z ζ p j) x
    ritzFiniteEval z (ritzPotentialModes ε z ζ) x=
      -(3/40:ℂ)*F 4 4-F 1 1/2+(3/40:ℂ)*F 5 1-(3/40:ℂ)*ε*F 4 2 ∧
    ritzFiniteEval z (ritzSecondModes ε z ζ) x=(3/10:ℂ)*F 4 2 := by
  intro F
  constructor <;> dsimp only [F,ritzFiniteEval,ritzPotentialModes,ritzSecondModes]
  · simp only [div_eq_mul_inv,mul_sum,sum_mul,←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl;intro n _
    apply sum_congr rfl;intro k _;ring
  · simp only [mul_sum,mul_assoc]

end KS.Stability
