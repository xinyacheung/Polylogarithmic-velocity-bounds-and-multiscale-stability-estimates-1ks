import KS.Stability.Ritz.ModeLedgerProjected
import KS.Stability.Ritz.ActualHighModes
import KS.Stability.Ritz.CurvatureKernel

open MeasureTheory Set Complex
namespace KS.Stability.RitzModeLedger
open RitzFiniteFields

private theorem abs_moment {z : ℂ} (zp : 0<z.re) (A : RitzCoeffs) (a0:A 0 0=0)
    (j : ℕ) (s : ℝ) :
    IntegrableOn (fun x : ℝ => |x-s|^j * |field z A x|) (Ioi s) := by
  have H := ((finite_integrable zp A a0 j s).re).norm
  change IntegrableOn (fun x : ℝ => |((((x-s:ℝ):ℂ)^j)*ritzFiniteEval z A x).re|) (Ioi s) at H
  simpa only [Real.norm_eq_abs,←Complex.ofReal_pow,Complex.re_ofReal_mul,abs_mul,abs_pow,field] using H

theorem schur_measured (ε : ℝ) (z ζ : ℂ) (zp : 0<z.re) (odd : Bool) (g : ℝ → ℝ)
    (gm : Measurable g) (gi : MemLp g 2 ritzHalfMeasure)
    (loc : ∀ x≥0,IntervalIntegrable g volume 0 x) :
    let V := field z (ritzPotentialModes ε z ζ)
    let D := field z (ritzSecondModes ε z ζ)
    schurValue V D g odd =
      measured (field z (t0 ε z ζ)) (field z (t1 ε z ζ)) (shockRitzFreeRow V D odd)
       (shockRitzFreeScalar V D odd) g := by
  intro V D
  have v0 : ritzPotentialModes ε z ζ 0 0=0 := by simp [ritzPotentialModes,ritzJetCoeffs,ritzRate]
  have d0 : ritzSecondModes ε z ζ 0 0=0 := by simp [ritzSecondModes,ritzJetCoeffs,ritzRate]
  have cm (A : RitzCoeffs) : Continuous (field z A) := by unfold field ritzFiniteEval;fun_prop
  have iv : IntegrableOn (fun x => |V x| *x^3) (Ioi 0) := by
    refine (abs_moment zp _ v0 3 0).congr_fun ?_ measurableSet_Ioi
    intro x hx;simp [abs_of_pos (show 0<x from hx),V,mul_comm]
  have id' : IntegrableOn (fun x => |D x| *x) (Ioi 0) := by
    refine (abs_moment zp _ d0 1 0).congr_fun ?_ measurableSet_Ioi
    intro x hx;simp [abs_of_pos (show 0<x from hx),D,mul_comm]
  have w : IntegrableOn (fun x => |V x| *(1+x)^3) (Ioi 0) := by
    have H := (abs_moment zp _ v0 3 (-1)).mono_set (Ioi_subset_Ioi (by norm_num : (-1:ℝ)≤0))
    refine H.congr_fun ?_ measurableSet_Ioi
    intro x hx
    simp [V,abs_of_pos (show 0<x+1 by linarith [show 0<x from hx]),mul_comm,add_comm]
  have E := shock_ritz_curvature_kernel V D g (cm _).measurable (cm _).measurable gm gi loc w iv id'
  have T (s : ℝ) : (∫ x in Ici s,V x*(x-s)^2)+(∫ x in Ici s,D x) = field z (t0 ε z ζ) s := by
    symm
    simpa only [tail,integral_Ici_eq_integral_Ioi,pow_zero,one_mul,mul_comm] using (finite_tail_fields ε z ζ zp s).1
  have Y (s : ℝ) : (∫ x in Ici s,V x*(x-s)) = field z (t1 ε z ζ) s := by
    symm
    simpa only [tail,integral_Ici_eq_integral_Ioi,pow_one,mul_comm] using (finite_tail_fields ε z ζ zp s).2
  dsimp only at E
  simp_rw [T,Y] at E
  exact congrArg (fun t => t - (∫ x,shockRitzFreeRow V D odd x*g x ∂ritzHalfMeasure)^2/(shockRitzFreeScalar V D odd)) E

end KS.Stability.RitzModeLedger