import KS.Stability.ShockProfiles.SeriesSpatialModes
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
open Complex Finset
namespace KS.Stability
/-- Derivative of the shooting monomial at the origin of the spatial
coordinate, along a real parameter direction η. -/
noncomputable def shockShotMonomial (ζ η : ℂ) (k l : ℕ) : ℂ :=
  ((k:ℂ)*ζ^(k-1)*η)*(star ζ)^l + ζ^k*((l:ℂ)*(star ζ)^(l-1)*star η)
noncomputable def shockShotDerivative (ε : ℝ) (z ζ η : ℂ) (j n : ℕ) : ℂ :=
  ∑ k : Fin (n+2),shockCoefficients ε z n k*(-shockMode z n k)^j*
    shockShotMonomial ζ η k.val (n+1-k.val)
theorem shock_series_shooting_layer_deriv (ε : ℝ) (z η : ℂ) (j n : ℕ)
    {w : ℝ→ℂ} {t : ℝ} (dw : HasDerivAt w η t) :
    HasDerivAt (fun s => shockSpatialLayer ε z (w s) j n 0)
      (shockShotDerivative ε z (w t) η j n) t := by
  apply HasDerivAt.fun_sum
  intro k _
  let a := shockCoefficients ε z n k
  let b := -shockMode z n k
  let l := n+1-k.val
  have ds : HasDerivAt (fun s=>star (w s)) (star η) t := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t dw
  have H := (((dw.pow k.val).mul (ds.pow l)).const_mul (a*b^j))
  apply H.congr_of_eventuallyEq _ |>.congr_deriv
  · dsimp [shockShotMonomial]
  · apply Filter.Eventually.of_forall;intro s
    simp [a,b,l]; ring

theorem shock_shooting_monomial_bound (ζ η : ℂ) (k l : ℕ) (wp : ‖ζ‖≤1/2) (dp : ‖η‖≤1) :
    ‖shockShotMonomial ζ η k l‖≤2*((k:ℝ)+(l:ℝ))*(1/2:ℝ)^(k+l) := by
  have mono {w v : ℂ} (hw : ‖w‖≤1/2) (hv : ‖v‖≤1) (m : ℕ) :
      ‖(m:ℂ)*w^(m-1)*v‖≤2*(m:ℝ)*(1/2:ℝ)^m := by
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_sub_one,norm_mul,Complex.norm_natCast,norm_pow]
      have h := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw m) (Nat.cast_nonneg (m+1))) hv (norm_nonneg v) (by positivity)
      rw [pow_succ];push_cast at h ⊢;linarith only [h]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul (ζ^k),norm_pow,norm_pow,norm_star]
  have h := add_le_add (mul_le_mul (mono wp dp k) (pow_le_pow_left₀ (norm_nonneg _) wp l) (by positivity) (by positivity))
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) wp k) (mono (w:=star ζ) (v:=star η) (by simpa using wp) (by simpa using dp) l) (norm_nonneg _) (by positivity))
  rw [pow_add];nlinarith only [h]


end KS.Stability
