import KS.Stability.Ritz.GramCosts
import KS.Stability.Ritz.ScriptCross
open Set MeasureTheory Finset
namespace KS.Stability.RitzGram
open RitzFiniteFields

theorem finite_half_fields (ε:ℝ) (z ζ:ℂ) (zp:0<z.re) (odd:Bool) :
    let V:=field z (ritzPotentialModes ε z ζ)
    let D:=field z (ritzSecondModes ε z ζ)
    let b:=shockRitzFreeRow V D odd
    let T:=field z (col ε z ζ .t)
    let Y:=field z (col ε z ζ .y)
    let Q:=field z (col ε z ζ .q)
    let A:=field z (col ε z ζ .v)
    Continuous V ∧ Continuous D ∧ (∀ j:ℕ, IntegrableOn (fun x:ℝ=>x^j*V x) (Ioi 0) ∧ IntegrableOn (fun x:ℝ=>x^j*D x) (Ioi 0)) ∧
    (∀ x:ℝ,T x=(∫ y in Ici x,V y*(y-x)^2)+∫ y in Ici x,D y) ∧
    (∀ x:ℝ,Y x=∫ y in Ici x,V y*(y-x)) ∧ (∀ x:ℝ,A x=∫ y in Ici x,V y) ∧
    (∀ x:ℝ,Q x=Y x+D x) ∧ Measurable Y ∧ Measurable A ∧
    MemLp b 2 ritzHalfMeasure ∧ MemLp (deriv b) 2 ritzHalfMeasure ∧
    ∀ L:ℝ,AbsolutelyContinuousOnInterval b 0 L := by
  intro V D b T Y Q A
  have smooth (a:RitzCoeffs):ContDiff ℝ 1 (field z a):=by
    change ContDiff ℝ 1 (fun x=>Complex.reCLM (ritzFiniteEval z a x))
    have emb : ContDiff ℝ 1 ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
    apply Complex.reCLM.contDiff.comp;unfold ritzFiniteEval;fun_prop (disch := assumption)
  have v0:ritzPotentialModes ε z ζ 0 0=0:=by simp [ritzPotentialModes,ritzJetCoeffs,ritzRate]
  have d0:ritzSecondModes ε z ζ 0 0=0:=by simp [ritzSecondModes,ritzJetCoeffs,ritzRate]
  have i (a:RitzCoeffs) (z0:a 0 0=0) (j:ℕ): IntegrableOn (fun x:ℝ=>x^j*field z a x) (Ioi 0) volume:=by
    have H:IntegrableOn (fun x:ℝ=>(((x-0:ℝ):ℂ)^j*ritzFiniteEval z a x).re) (Ioi 0) volume :=
        (finite_integrable zp a z0 j 0).re
    simpa only [sub_zero,←Complex.ofReal_pow,Complex.re_ofReal_mul,field] using H
  have TY (x:ℝ):T x=tail V 2 x+tail D 0 x ∧ Y x=tail V 1 x:=finite_tail_fields ε z ζ zp x
  have AX (x:ℝ):A x=tail V 0 x := by
    have H:=finite_tail_real zp _ v0 0 x
    change field z (col ε z ζ .v) x=_
    rw [H]
    unfold field ritzFiniteEval;congr 1
    apply sum_congr rfl;intro n _;apply sum_congr rfl;intro k _
    by_cases zero:n=0
    · subst n;have hk:k.val=0:=by omega
      simp [col,v0,ritzTailCoeffs]
    · simp [col,ritzTailCoeffs,zero]
  have rep (x:ℝ):=finite_columns_derivative ε z ζ zp odd x
  have zz (c:Col) (j:ℕ):=finite_field_l2 zp _ (col_zero ε z ζ c) j
  have plain (c:Col):MemLp (field z (col ε z ζ c)) 2 ritzHalfMeasure:=by simpa only [pow_zero,one_mul] using zz c 0
  have weighted (c:Col):MemLp (fun x:ℝ=>x*field z (col ε z ζ c) x) 2 ritzHalfMeasure:=by simpa only [pow_one] using zz c 1
  refine ⟨(smooth _).continuous,(smooth _).continuous,fun j=>⟨i _ v0 j,i _ d0 j⟩,?_,?_,?_,fun x=>field_plus ..,
    (smooth _).continuous.measurable,(smooth _).continuous.measurable,finite_rank_l2 ε z ζ zp odd,?_,?_⟩
  · intro x;simpa only [tail,integral_Ici_eq_integral_Ioi,pow_zero,one_mul,mul_comm (V _) _] using (TY x).1
  · intro x;simpa only [tail,integral_Ici_eq_integral_Ioi,pow_one,mul_comm (V _) _] using (TY x).2
  · intro x;simpa only [tail,integral_Ici_eq_integral_Ioi,pow_zero,one_mul] using AX x
  · have eq (x:ℝ):deriv b x= -(if odd then Q x+x*A x else A x):=(rep x).2
    cases h:odd
    · exact (memLp_congr_ae (Filter.Eventually.of_forall (fun x=>(by simpa only [h,Bool.false_eq_true,ite_false] using (eq x).symm : -(A x)=deriv b x)))).mp (plain .v).neg
    · exact (memLp_congr_ae (Filter.Eventually.of_forall (fun x=>(by simpa only [h,ite_true] using (eq x).symm : -(Q x+x*A x)=deriv b x)))).mp ((plain .q).add (weighted .v)).neg
  · intro L
    have eq (x:ℝ):b x=(if odd then T x+x*Y x else Y x):=(rep x).1
    have regular:ContDiff ℝ 1 b:=by
      rw [funext eq]
      cases odd
      · exact smooth _
      · exact (smooth _).add (contDiff_id.mul (smooth _))
    exact regular.contDiffOn.absolutelyContinuousOnInterval
end KS.Stability.RitzGram
