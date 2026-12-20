import KS.Stability.Ritz.GramColumns
open Complex Finset Set MeasureTheory
namespace KS.Stability.RitzGram
open RitzFiniteFields

theorem finite_columns_derivative (ε:ℝ) (z ζ:ℂ) (zp:0<z.re) (odd:Bool) (x:ℝ) :
    let V:=field z (ritzPotentialModes ε z ζ)
    let D:=field z (ritzSecondModes ε z ζ)
    let Y:=field z (col ε z ζ .y)
    let T:=field z (col ε z ζ .t)
    let Q:=field z (col ε z ζ .q)
    let P:=field z (col ε z ζ .v)
    let b:=shockRitzFreeRow V D odd
    b x=(if odd then T x+x*Y x else Y x) ∧ deriv b x= -(if odd then Q x+x*P x else P x) := by
  intro V D Y T Q P b
  refine ⟨finite_rank_fields ε z ζ zp x odd,?_⟩
  have negf (A B:RitzCoeffs) (h:∀ n (k:Fin (n+1)),A n k.val= -B n k.val) :
      field z A x= -field z B x := by
    dsimp only [field,ritzFiniteEval]
    simp_rw [h,neg_mul,sum_neg_distrib,Complex.neg_re]
  have dy (n:ℕ) (k:Fin (n+1)):dif z (t1 ε z ζ) n k.val= -col ε z ζ .v n k.val := by
    dsimp only [dif,t1,col];by_cases h:ritzRate z n k.val=0
    · simp [h]
    · field_simp
  have dt (n:ℕ) (k:Fin (n+1)):plus (dif z (t0 ε z ζ)) (t1 ε z ζ) n k.val= -col ε z ζ .q n k.val := by
    dsimp only [plus,dif,t0,t1,col]
    by_cases h:ritzRate z n k.val=0
    · simp [h,ritzSecondModes,ritzJetCoeffs]
    · field_simp; ring
  have h:= (rank_poly ε z ζ zp odd x).2
  cases odd
  · have F: plus (dif z (rankA ε z ζ false)) (rankB ε z ζ false)=dif z (t1 ε z ζ) := by funext n k;simp [rankA,rankB,plus]
    rw [F,negf _ _ dy] at h
    simpa [rankB,dif,field,ritzFiniteEval,P] using h
  · change deriv b x=field z (plus (dif z (t0 ε z ζ)) (t1 ε z ζ)) x+x*field z (dif z (t1 ε z ζ)) x at h
    rw [negf _ _ dy,negf _ _ dt] at h
    simpa only [ite_true,neg_add_rev,mul_neg,add_comm,Q,P] using h

noncomputable def gram (ε:ℝ) (z ζ:ℂ) (A B:Col) (j:ℕ):=cost z (col ε z ζ A) (col ε z ζ B) j

theorem actual_gram_costs (ε:ℝ) (z ζ:ℂ) (zp:0<z.re) (odd:Bool) :
    let V:=field z (ritzPotentialModes ε z ζ)
    let D:=field z (ritzSecondModes ε z ζ)
    let b:=shockRitzFreeRow V D odd
    let Y:=field z (col ε z ζ .y)
    let Q:=field z (col ε z ζ .q)
    let P:=field z (col ε z ζ .v)
    let M:=fun x:ℝ=>x*(Y x)^2+x*(Q x)^2+x^2*Q x*P x+(x^3/3)*(P x)^2
    let G:=gram ε z ζ
    (∫ x,(b x)^2 ∂ritzHalfMeasure)= (if odd then G .t .t 0+2*G .t .y 1+G .y .y 2 else G .y .y 0) ∧
    (∫ x,(deriv b x)^2 ∂ritzHalfMeasure)= (if odd then G .q .q 0+2*G .q .v 1+G .v .v 2 else G .v .v 0) ∧
    Integrable M ritzHalfMeasure ∧
    (∫ x,M x ∂ritzHalfMeasure)= G .y .y 1+G .q .q 1+G .q .v 2+G .v .v 3/3 := by
  intro V D b Y Q P M G
  let K:=col ε z ζ
  let I:=fun (a c:Col) (j:ℕ) (x:ℝ)=>x^j*field z (K a) x*field z (K c) x
  have E (a c:Col) (j:ℕ): IntegrableOn (I a c j) (Ioi 0) volume ∧
      (∫ x in Ioi (0:ℝ),I a c j x)=G a c j :=
    cost_integral zp _ _ (col_zero ε z ζ a) (col_zero ε z ζ c) j
  have sq (a:Col):(∫ x in Ioi (0:ℝ),(field z (K a) x)^2)=G a a 0:=by
    simpa only [I,pow_zero,one_mul,pow_two] using (E a a 0).2
  have af (a c:Col): (∫ x in Ioi (0:ℝ),(field z (K a) x+x*field z (K c) x)^2)=G a a 0+2*G a c 1+G c c 2 :=
    affine_square zp _ _ (col_zero ε z ζ a) (col_zero ε z ζ c)
  have f (x:ℝ): b x=(if odd then field z (K .t) x+x*Y x else Y x) ∧ deriv b x= -(if odd then Q x+x*P x else P x) :=finite_columns_derivative ε z ζ zp odd x
  have rhs (x:ℝ):M x=I .y .y 1 x+I .q .q 1 x+I .q .v 2 x+(1/3)*I .v .v 3 x:=by dsimp only [M,Y,Q,P,I,K];ring
  have I1:=((E .y .y 1).1.add (E .q .q 1).1)
  have I2:IntegrableOn (fun x=>I .y .y 1 x+I .q .q 1 x+I .q .v 2 x) (Ioi 0) volume :=I1.add (E .q .v 2).1
  have I3:IntegrableOn (fun x=>(1/3:ℝ)*I .v .v 3 x) (Ioi 0) volume :=(E .v .v 3).1.const_mul _
  refine ⟨?_,?_,?_,?_⟩
  · cases h:odd
    · have R (x:ℝ):b x=Y x:=by simpa only [h,Bool.false_eq_true,ite_false] using (f x).1
      simp_rw [R];exact sq .y
    · have R (x:ℝ):b x=field z (K .t) x+x*Y x:=by simpa only [h,ite_true] using (f x).1
      simp_rw [R];exact af .t .y
  · cases h:odd
    · have R (x:ℝ):deriv b x= -P x:=by simpa only [h,Bool.false_eq_true,ite_false] using (f x).2
      simp_rw [R,neg_sq];exact sq .v
    · have R (x:ℝ):deriv b x= -(Q x+x*P x):=by simpa only [h,ite_true] using (f x).2
      simp_rw [R,neg_sq];exact af .q .v
  · exact (I2.add I3).congr_fun (fun x _=>(rhs x).symm) measurableSet_Ioi
  · unfold ritzHalfMeasure;simp_rw [rhs];rw [integral_add I2 I3,integral_const_mul]
    have I1':IntegrableOn (fun x=>I .y .y 1 x+I .q .q 1 x) (Ioi 0) volume := I1
    rw [integral_add I1' (E .q .v 2).1,integral_add (E .y .y 1).1 (E .q .q 1).1]
    rw [(E .y .y 1).2,(E .q .q 1).2,(E .q .v 2).2,(E .v .v 3).2];ring
end KS.Stability.RitzGram
