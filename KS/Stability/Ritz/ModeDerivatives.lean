import KS.Stability.Ritz.PowerJets
import KS.Stability.ShockProfiles.SeriesSmoothJets
open Complex
namespace KS.Stability.RitzMode
theorem eval_deriv (u : RitzMode) (j : ℕ) (x : ℝ) :
    HasDerivAt (fun y=>u.eval y j) (u.eval x (j+1)) x := by
  have hc : HasDerivAt (fun y : ℂ => Complex.exp (-u.decay*y)) (Complex.exp (-u.decay*(x:ℂ))*(-u.decay)) (x:ℂ) := by
    simpa only [id_eq,mul_one] using! (((hasDerivAt_id (x:ℂ)).const_mul (-u.decay)).cexp)
  apply (hc.comp_ofReal.const_mul (u.coeff*(-u.decay)^j)).congr_deriv
  unfold eval;rw [pow_succ];ring
theorem value_deriv (l : List RitzMode) (j : ℕ) (x : ℝ) :
    HasDerivAt (fun y=>value l y j) (value l x (j+1)) x := by
  induction l with
  | nil => simpa [value] using hasDerivAt_const x (0:ℂ)
  | cons h t ih => exact (eval_deriv h j x).add ih
end KS.Stability.RitzMode
