import KS.Stability.Ritz.DecayingMoments
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
open Complex Real MeasureTheory Set Filter
open scoped Topology
namespace KS.Stability
noncomputable def ritzLaplace (b : ℂ) (j : ℕ) (x : ℝ) := (x:ℂ)^j*Complex.exp (-b*x)
theorem ritz_laplace_norm (b : ℂ) (j : ℕ) {x : ℝ} (hx : 0≤x) :
    ‖ritzLaplace b j x‖=x^j*Real.exp (-b.re*x) := by
  simp [ritzLaplace,norm_pow,Complex.norm_exp,Complex.mul_re,Real.norm_eq_abs,abs_of_nonneg hx]
theorem ritz_laplace_integrable {b : ℂ} (hb : 0<b.re) (j : ℕ) :
    IntegrableOn (ritzLaplace b j) (Ioi 0) := by
  have H:=integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=(j:ℝ)) (b:=b.re)
    (lt_of_lt_of_le (by norm_num : (-1:ℝ)<0) (Nat.cast_nonneg j)) (by norm_num) hb
  have cont : Continuous (ritzLaplace b j) := by unfold ritzLaplace;fun_prop
  apply H.mono' cont.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [ritz_laplace_norm b j hx.le];simp [Real.rpow_natCast]
theorem ritz_laplace_limit {b : ℂ} (hb : 0<b.re) (j : ℕ) :
    Tendsto (ritzLaplace b j) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have H:=tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (j:ℝ) b.re hb
  apply H.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  simp [ritz_laplace_norm b j hx]
theorem ritz_laplace_deriv (b : ℂ) (j : ℕ) (x : ℝ) :
    HasDerivAt (ritzLaplace b (j+1)) ((j+1:ℕ)*ritzLaplace b j x-b*ritzLaplace b (j+1) x) x := by
  have hc:=(((hasDerivAt_id (x:ℂ)).const_mul (-b)).cexp)
  have H:=(((hasDerivAt_id (x:ℂ)).pow (j+1)).mul hc).comp_ofReal
  apply H.congr_deriv
  simp [ritzLaplace,pow_succ];ring
theorem ritz_laplace_moment {b : ℂ} (hb : 0<b.re) (j : ℕ) :
    ∫ x in Ioi (0:ℝ),ritzLaplace b j x=(j.factorial:ℂ)/b^(j+1) := by
  have nz : b≠0 := by intro h;subst b;simp at hb
  induction j with
  | zero =>
    simpa [ritzLaplace] using integral_exp_mul_complex_Ioi (a:= -b) (by simpa using hb) 0
  | succ j ih =>
    let g:=fun x=>((j+1:ℕ):ℂ)*ritzLaplace b j x-b*ritzLaplace b (j+1) x
    have I : IntegrableOn g (Ioi 0) := ((ritz_laplace_integrable hb j).const_mul _).sub ((ritz_laplace_integrable hb (j+1)).const_mul _)
    have E:=integral_Ioi_of_hasDerivAt_of_tendsto' (fun x (_ : x∈Ici (0:ℝ))=>ritz_laplace_deriv b j x) I (ritz_laplace_limit hb (j+1))
    change (∫ x in Ioi (0:ℝ),((j+1:ℕ):ℂ)*ritzLaplace b j x-b*ritzLaplace b (j+1) x)=0-ritzLaplace b (j+1) 0 at E
    rw [integral_sub ((ritz_laplace_integrable hb j).const_mul _) ((ritz_laplace_integrable hb (j+1)).const_mul _),integral_const_mul,integral_const_mul,ih] at E
    rw [show ritzLaplace b (j+1) 0=0 by simp [ritzLaplace],sub_zero] at E
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ b (j+1)]
    field_simp [nz] at E ⊢
    push_cast at E ⊢
    linear_combination -E


end KS.Stability
