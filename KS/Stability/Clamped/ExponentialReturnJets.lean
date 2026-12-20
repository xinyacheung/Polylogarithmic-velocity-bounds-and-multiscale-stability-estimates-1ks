import KS.Stability.Clamped.ExponentialJet

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

private theorem norm_three_sq (x y z : CellL2) :
    ‖x+y+z‖^2≤3*‖x‖^2+3*‖y‖^2+3*‖z‖^2 := by
  have h : ‖x+y+z‖≤‖x‖+‖y‖+‖z‖ := by
    calc
      _ ≤ ‖x+y‖+‖z‖ := norm_add_le _ _
      _ ≤ _ := by gcongr; exact norm_add_le _ _
  have hs := mul_self_le_mul_self (norm_nonneg (x+y+z)) h
  nlinarith only [hs,sq_nonneg (‖x‖-‖y‖),sq_nonneg (‖y‖-‖z‖),sq_nonneg (‖z‖-‖x‖)]

private theorem norm_two_sq (x y : CellL2) :
    ‖x+y‖^2≤2*‖x‖^2+2*‖y‖^2 := by
  have hs := mul_self_le_mul_self (norm_nonneg (x+y)) (norm_add_le x y)
  nlinarith only [hs,sq_nonneg (‖x‖-‖y‖)]

/-- Inverse exponential conjugation of the same weak jet.  These are identities
of L² vectors, so they require neither pointwise representatives nor extra traces. -/
theorem exp_return_jet_identities (p dp z : CellL2) (β : ℝ) :
    let X := cellExp β p
    let Y := cellExp β dp+β • X
    let Z := cellExp β z+(2*β) • cellExp β dp+β^2 • X
    cellExp β dp=Y-β • X ∧
      cellExp β z=Z-(2*β) • Y+β^2 • X := by
  dsimp only
  constructor
  · abel
  · module

/-- Physical-width scaled inverse-jet bounds.  The rate parameter enters only
polynomially; in particular there is no exp(|β|) return cost. -/
theorem exp_return_derivatives_bound {p dp z : CellL2}
    (H : CellZeroTraceJet p dp z) (d β k : ℝ)
    (hd : 0<d) (hk : 1≤k) (hβ : |β|≤d*k) :
    let X := cellExp β p
    let Z := cellExp β z+(2*β) • cellExp β dp+β^2 • X
    d⁻¹^2*‖cellExp β dp‖^2≤d⁻¹^4*‖Z‖^2+3*k^2*‖X‖^2 ∧
    d⁻¹^4*‖cellExp β z‖^2≤9*d⁻¹^4*‖Z‖^2+9*k^4*‖X‖^2 := by
  intro X Z
  let Y := cellExp β dp+β • X
  have he := exp_return_jet_identities p dp z β
  change cellExp β dp=Y-β • X ∧ cellExp β z=Z-(2*β) • Y+β^2 • X at he
  have hI : ‖Y‖^2≤‖Z‖*‖X‖ := zero_jet_interpolation (exp_zero_trace_jet H β)
  have h1 : ‖cellExp β dp‖^2≤2*‖Y‖^2+2*β^2*‖X‖^2 := by
    rw [he.1,sub_eq_add_neg]
    have h := norm_two_sq Y (-(β • X))
    simpa only [norm_neg,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_assoc] using h
  have h2 : ‖cellExp β z‖^2≤3*‖Z‖^2+12*β^2*‖Y‖^2+3*β^4*‖X‖^2 := by
    rw [he.2,sub_eq_add_neg]
    have h := norm_three_sq Z (-((2*β) • Y)) (β^2 • X)
    simp only [norm_neg,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h
    nlinarith only [h]
  have hk0 : 0≤k := le_trans zero_le_one hk
  have hcap : d⁻¹^2*β^2≤k^2 := by
    have ha : |β|/d≤k := (div_le_iff₀ hd).mpr (by simpa only [mul_comm] using hβ)
    have hh := mul_self_le_mul_self (div_nonneg (abs_nonneg β) hd.le) ha
    simpa only [div_eq_mul_inv,mul_pow,← pow_two,sq_abs,mul_comm] using hh
  have hcap4 : d⁻¹^4*β^4≤k^4 := by
    have hh := mul_self_le_mul_self (show 0≤d⁻¹^2*β^2 by positivity) hcap
    nlinarith only [hh]
  have hI' := mul_le_mul_of_nonneg_left hI (show 0≤d⁻¹^2 by positivity)
  have hY : 2*d⁻¹^2*‖Y‖^2≤d⁻¹^4*‖Z‖^2+‖X‖^2 := by
    nlinarith only [hI',sq_nonneg (d⁻¹^2*‖Z‖-‖X‖)]
  have hYβ : 12*d⁻¹^4*β^2*‖Y‖^2≤6*d⁻¹^4*‖Z‖^2+6*k^4*‖X‖^2 := by
    have hIb := mul_le_mul_of_nonneg_left hI (show 0≤12*d⁻¹^4*β^2 by positivity)
    have hc := mul_le_mul_of_nonneg_right hcap4 (sq_nonneg ‖X‖)
    nlinarith only [hIb,hc,mul_nonneg (show 0≤d⁻¹^4 by positivity)
      (sq_nonneg (‖Z‖-β^2*‖X‖))]
  constructor
  · have hh := mul_le_mul_of_nonneg_left h1 (show 0≤d⁻¹^2 by positivity)
    have hc := mul_le_mul_of_nonneg_right hcap (sq_nonneg ‖X‖)
    have hkk : 1≤k^2 := by nlinarith [sq_nonneg (k-1)]
    have hkn := mul_le_mul_of_nonneg_right hkk (sq_nonneg ‖X‖)
    nlinarith only [hh,hc,hY,hkn]
  · have hh := mul_le_mul_of_nonneg_left h2 (show 0≤d⁻¹^4 by positivity)
    have hc := mul_le_mul_of_nonneg_right hcap4 (sq_nonneg ‖X‖)
    nlinarith only [hh,hc,hYβ]

end KS.Stability
