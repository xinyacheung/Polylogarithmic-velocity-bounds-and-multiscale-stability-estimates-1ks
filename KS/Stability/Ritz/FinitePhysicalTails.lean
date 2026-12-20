import KS.Stability.Ritz.FiniteCellFields
import KS.Stability.Ritz.RankLinear
open Complex MeasureTheory Finset Set
namespace KS.Stability.RitzFiniteFields

noncomputable def field (z:ℂ) (A:RitzCoeffs) (x:ℝ) := (ritzFiniteEval z A x).re
noncomputable def tail (A:ℝ→ℝ) (j:ℕ) (x:ℝ) := ∫ y in Ioi x,(y-x)^j*A y

theorem finite_integrable {z:ℂ} (zp:0<z.re) (A:RitzCoeffs) (a0:A 0 0=0) (j:ℕ) (x:ℝ) :
    IntegrableOn (fun y:ℝ=>((y-x:ℝ):ℂ)^j*ritzFiniteEval z A y) (Ioi x) := by
  simp only [ritzFiniteEval,mul_sum]
  apply integrable_finsetSum;intro n _
  apply integrable_finsetSum;intro k _
  by_cases hn:n=0
  · subst n;have hk:k.val=0:=by omega
    simp [a0]
  · have R : 0<(ritzRate z n k.val).re := by
      rw [ritz_bin_rate_real _ (Nat.le_of_lt_succ k.isLt)];positivity
    have H:IntegrableOn (fun y:ℝ=>A n k.val*(((y-x:ℝ):ℂ)^j*Complex.exp (-ritzRate z n k.val*y))) (Ioi x) volume :=
      (ritz_shifted_integrable R x j).const_mul _
    apply H.congr_fun _ measurableSet_Ioi
    intro y _;ring

theorem finite_tail_real {z:ℂ} (zp:0<z.re) (A:RitzCoeffs) (a0:A 0 0=0) (j:ℕ) (x:ℝ) :
    tail (field z A) j x=field z (ritzTailCoeffs z A j) x := by
  have H:=integral_re (𝕜:=ℂ) (finite_integrable zp A a0 j x)
  change (∫ y in Ioi x,(((y-x:ℝ):ℂ)^j*ritzFiniteEval z A y).re)=(∫ y in Ioi x,((y-x:ℝ):ℂ)^j*ritzFiniteEval z A y).re at H
  simp_rw [←Complex.ofReal_pow,Complex.re_ofReal_mul] at H
  simp only [Complex.ofReal_pow] at H
  rw [ritz_finite_tail zp A a0] at H
  exact H

theorem finite_tail_fields (ε:ℝ) (z ζ:ℂ) (zp:0<z.re) (x:ℝ) :
    let V:=field z (ritzPotentialModes ε z ζ)
    let D:=field z (ritzSecondModes ε z ζ)
    field z (t0 ε z ζ) x=tail V 2 x+tail D 0 x ∧ field z (t1 ε z ζ) x=tail V 1 x := by
  intro V D
  have v0:ritzPotentialModes ε z ζ 0 0=0:=by simp [ritzPotentialModes,ritzJetCoeffs,ritzRate]
  have d0:ritzSecondModes ε z ζ 0 0=0:=by simp [ritzSecondModes,ritzJetCoeffs,ritzRate]
  change _=tail (field z _) 2 x+tail (field z _) 0 x ∧ _=tail (field z _) 1 x
  rw [finite_tail_real zp _ v0,finite_tail_real zp _ d0,finite_tail_real zp _ v0]
  have t (n:ℕ) (k:Fin (n+1)) :
      t0 ε z ζ n k.val = ritzTailCoeffs z (ritzPotentialModes ε z ζ) 2 n k.val + ritzTailCoeffs z (ritzSecondModes ε z ζ) 0 n k.val ∧
      t1 ε z ζ n k.val = ritzTailCoeffs z (ritzPotentialModes ε z ζ) 1 n k.val := by
    by_cases h:n=0
    · subst n;have hk:k.val=0:=by omega
      simp [t0,t1,v0,d0,ritzTailCoeffs]
    · simp [t0,t1,ritzTailCoeffs,h,Nat.factorial];ring
  constructor
  · simp only [field,ritzFiniteEval,←Complex.add_re,←sum_add_distrib]
    congr 1;apply sum_congr rfl;intro n _;apply sum_congr rfl;intro k _
    rw [(t n k).1,add_mul]
  · unfold field ritzFiniteEval
    congr 1;apply sum_congr rfl;intro n _;apply sum_congr rfl;intro k _
    rw [(t n k).2]

theorem finite_rank_fields (ε:ℝ) (z ζ:ℂ) (zp:0<z.re) (s:ℝ) (odd:Bool) :
    let V:=field z (ritzPotentialModes ε z ζ)
    let D:=field z (ritzSecondModes ε z ζ)
    shockRitzFreeRow V D odd s =
      (if odd then field z (t0 ε z ζ) s + s*field z (t1 ε z ζ) s else field z (t1 ε z ζ) s) := by
  intro V D
  obtain ⟨T,Y⟩:=finite_tail_fields ε z ζ zp s
  change field z _ s=tail V 2 s+tail D 0 s at T
  change field z _ s=tail V 1 s at Y
  rw [T,Y];cases odd
  · simp only [shockRitzFreeRow,Bool.false_eq_true,ite_false,pow_zero,mul_one,add_zero,tail,pow_one,integral_Ici_eq_integral_Ioi]
    apply setIntegral_congr_fun measurableSet_Ioi;intro x _;ring
  · simp only [shockRitzFreeRow,ite_true,pow_one,tail,pow_zero,one_mul,integral_Ici_eq_integral_Ioi]
    have v0:ritzPotentialModes ε z ζ 0 0=0:=by simp [ritzPotentialModes,ritzJetCoeffs,ritzRate]
    have vi (j:ℕ) : IntegrableOn (fun x:ℝ=>(x-s)^j*V x) (Ioi s) := by
      have I:IntegrableOn (fun x:ℝ=>(((x-s:ℝ):ℂ)^j*ritzFiniteEval z (ritzPotentialModes ε z ζ) x).re) (Ioi s) volume :=
        (finite_integrable zp _ v0 j s).re
      simpa only [V,field,←Complex.ofReal_pow,Complex.re_ofReal_mul] using I
    have eq (x:ℝ):V x*x*(x-s)=(x-s)^2*V x+s*((x-s)^1*V x):=by ring
    simp_rw [eq]
    rw [integral_add (vi 2) ((vi 1).const_mul s),integral_const_mul]
    simp only [pow_one]
    ring
theorem rank_cell (T Y:ℝ→ℝ) (tc:Continuous T) (yc:Continuous Y) (L:ℝ) (odd:Bool) :
    (∫ t:ℝ in 0..(1/128:ℝ),(if odd then T (L+t)+(L+t)*Y (L+t) else Y (L+t)))=
      (if odd then channel L T Y (fun _=>0) 0 + L*channel L T Y (fun _=>0) 1 else channel L T Y (fun _=>0) 1) := by
  cases odd
  · rfl
  · change (∫ t:ℝ in 0..(1/128:ℝ),T (L+t)+(L+t)*Y (L+t))= (∫ t:ℝ in 0..(1/128:ℝ),T (L+t)+t*Y (L+t))+L*∫ t:ℝ in 0..(1/128:ℝ),Y (L+t)
    have E (t:ℝ):T (L+t)+(L+t)*Y (L+t)=(T (L+t)+t*Y (L+t))+L*Y (L+t):=by ring
    simp_rw [E];rw [intervalIntegral.integral_add,intervalIntegral.integral_const_mul]
    all_goals apply Continuous.intervalIntegrable;fun_prop

theorem finite_rank_cell (ε:ℝ) (z ζ:ℂ) (zp:0<z.re) (L:ℝ) (odd:Bool) :
    let V:=field z (ritzPotentialModes ε z ζ)
    let D:=field z (ritzSecondModes ε z ζ)
    let T:=field z (t0 ε z ζ)
    let Y:=field z (t1 ε z ζ)
    let X:=channel L T Y (fun _=>0) 0
    let B:=channel L T Y (fun _=>0) 1
    (∫ t:ℝ in 0..(1/128:ℝ),shockRitzFreeRow V D odd (L+t))=(if odd then X+L*B else B) := by
  intro V D T Y X B
  have C (A:RitzCoeffs):Continuous (field z A):=by
    unfold field ritzFiniteEval;fun_prop
  simp_rw [show ∀ x:ℝ,shockRitzFreeRow V D odd x=(if odd then T x+x*Y x else Y x) from fun x=>finite_rank_fields ε z ζ zp x odd]
  exact rank_cell T Y (C _) (C _) L odd

end KS.Stability.RitzFiniteFields
