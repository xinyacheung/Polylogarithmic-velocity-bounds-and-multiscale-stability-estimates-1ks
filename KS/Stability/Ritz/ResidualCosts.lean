import KS.Stability.Ritz.OmittedMoment
open Set MeasureTheory Filter
namespace KS.Stability
/-- Uniform omitted costs obtained by evaluating moments zero to three
at the protected physical decay 16, in both parity sectors. -/
theorem shock_ritz_residual_costs (v d:ℝ→ℝ) (odd:Bool)
    (_vm:Measurable v) (_dm:Measurable d)
    (mom:∀ j:ℕ,IntegrableOn (fun x=>|v x| *x^j) (Ioi 0) ∧
      (∫ x in Ioi (0:ℝ),|v x| *x^j)≤(245/10^12)*((j.factorial:ℝ)/16^(j+1)) ∧
      IntegrableOn (fun x=>|d x| *x^j) (Ioi 0) ∧
      (∫ x in Ioi (0:ℝ),|d x| *x^j)≤(88/10^14)*((j.factorial:ℝ)/16^(j+1))) :
    let j:ℕ:=if odd then 1 else 0
    |(∫ x in Ioi (0:ℝ),v x*x^(2*j))+(if odd then ∫ x in Ioi (0:ℝ),d x else 0)|≤16/10^12 ∧
    ((∫ x in Ioi (0:ℝ),|v x| *x^3)/3+(∫ x in Ioi (0:ℝ),|d x| *x))≤11/10^15 ∧
    ((∫ x in Ioi (0:ℝ),|v x| *(1+x^3))+(if odd then ∫ x in Ioi (0:ℝ),|d x| *(1+x) else 0))≤16/10^12:=by
  intro j
  have pos : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)),0<x:=ae_restrict_mem measurableSet_Ioi
  have mono (f:ℝ→ℝ) (n:ℕ) : |∫ x in Ioi (0:ℝ),f x*x^n|≤∫ x in Ioi (0:ℝ),|f x| *x^n:=by
    apply abs_integral_le_integral_abs.trans_eq
    apply integral_congr_ae;filter_upwards [pos] with x hx;rw [abs_mul,abs_of_nonneg (pow_nonneg hx.le n)]
  have sum (f:ℝ→ℝ) (p:ℕ) (i:IntegrableOn (fun x=>|f x| *x^0) (Ioi 0)) (ip:IntegrableOn (fun x=>|f x| *x^p) (Ioi 0)) :
      (∫ x in Ioi (0:ℝ),|f x| *(1+x^p))=(∫ x in Ioi (0:ℝ),|f x| *x^0)+(∫ x in Ioi (0:ℝ),|f x| *x^p):=by
    simp only [pow_zero,mul_one] at i ⊢
    simp_rw [mul_add,mul_one];rw [integral_add i ip]
  have Vsum:=sum v 3 (mom 0).1 (mom 3).1
  have Dsum:=sum d 1 (mom 0).2.2.1 (mom 1).2.2.1
  obtain ⟨_,v0,_,d0⟩:=mom 0
  obtain ⟨_,_,_,d1⟩:=mom 1
  obtain ⟨_,v2,_,_⟩:=mom 2
  obtain ⟨_,v3,_,_⟩:=mom 3
  have m0:=mono v 0;have m2:=mono v 2;have md:=mono d 0
  norm_num [Nat.factorial] at v0 d0 d1 v2 v3
  simp only [pow_zero,pow_one,mul_one] at Vsum Dsum m0 md
  constructor
  · cases odd with
    | false=>simp only [j,Bool.false_eq_true,ite_false,mul_zero,pow_zero,mul_one,add_zero];linarith
    | true=>
      simp only [j,ite_true,mul_one]
      exact (abs_add_le _ _).trans ((add_le_add m2 md).trans (by linarith))
  · constructor
    · linarith
    · cases odd <;> simp only [Bool.false_eq_true,ite_false,ite_true,add_zero,Vsum,Dsum] <;> linarith
end KS.Stability
