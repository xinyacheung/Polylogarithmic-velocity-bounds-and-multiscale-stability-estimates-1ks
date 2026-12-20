import KS.Stability.Ritz.FinitePairMoment
open Complex Set MeasureTheory Finset
namespace KS.Stability.RitzFiniteFields

noncomputable def plus (A B:RitzCoeffs) : RitzCoeffs:=fun n k=>A n k+B n k
noncomputable def dif (z:ℂ) (A:RitzCoeffs) : RitzCoeffs:=fun n k=>A n k*(-ritzRate z n k)
noncomputable def cost (z:ℂ) (A B:RitzCoeffs) (j:ℕ) : ℝ :=
  ∑ n∈range 33,∑ k:Fin (n+1),∑ m∈range 33,∑ l:Fin (m+1),
      pairMoment (A n k.val) (ritzRate z n k.val) (B m l.val) (ritzRate z m l.val) j

theorem field_plus (z:ℂ) (A B:RitzCoeffs) (x:ℝ):
    field z (plus A B) x=field z A x+field z B x := by
  simp only [field,ritzFiniteEval,plus,add_mul,sum_add_distrib,Complex.add_re]

theorem field_deriv (z:ℂ) (A:RitzCoeffs) (x:ℝ):
    HasDerivAt (field z A) (field z (dif z A) x) x := by
  change HasDerivAt (fun y=>field z A y) _ x
  simp only [field,ritzFiniteEval,Complex.re_sum,dif]
  apply HasDerivAt.fun_sum;intro n _;apply HasDerivAt.fun_sum;intro k _
  let b:=ritzRate z n k.val
  have H:HasDerivAt (fun y:ℂ=>A n k.val*Complex.exp (-b*y)) (A n k.val*(Complex.exp (-b*(x:ℂ))*(-b))) (x:ℂ):=by
    simpa only [id_eq,mul_one] using! ((((hasDerivAt_id (x:ℂ)).const_mul (-b)).cexp).const_mul (A n k.val))
  convert H.real_of_complex using 1
  congr 1;ring

noncomputable def rankA (ε:ℝ) (z ζ:ℂ) (odd:Bool) := if odd then t0 ε z ζ else t1 ε z ζ
noncomputable def rankB (ε:ℝ) (z ζ:ℂ) (odd:Bool) : RitzCoeffs:=if odd then t1 ε z ζ else fun _ _=>0

theorem rank_poly (ε:ℝ) (z ζ:ℂ) (zp:0<z.re) (odd:Bool) (x:ℝ) :
    let V:=field z (ritzPotentialModes ε z ζ)
    let D:=field z (ritzSecondModes ε z ζ)
    let A:=rankA ε z ζ odd
    let B:=rankB ε z ζ odd
    let b:=shockRitzFreeRow V D odd
    b x=field z A x+x*field z B x ∧ deriv b x=field z (plus (dif z A) B) x+x*field z (dif z B) x := by
  intro V D A B b
  have eq (s:ℝ):b s=field z A s+s*field z B s:=by
    rw [show b s=(if odd then field z (t0 ε z ζ) s+s*field z (t1 ε z ζ) s else field z (t1 ε z ζ) s) from finite_rank_fields ε z ζ zp s odd]
    cases odd <;> simp [A,B,rankA,rankB,field,ritzFiniteEval]
  have F: b=fun s=>field z A s+s*field z B s:=funext eq
  have H := (field_deriv z A x).add ((hasDerivAt_id x).mul (field_deriv z B x))
  refine ⟨eq x,?_⟩
  change HasDerivAt (fun s=>field z A s+s*field z B s) _ x at H
  rw [F,H.deriv,field_plus];dsimp only [id_eq];ring

theorem cost_integral {z:ℂ} (zp:0<z.re) (A B:RitzCoeffs) (a0:A 0 0=0) (b0:B 0 0=0) (j:ℕ) :
    IntegrableOn (fun x:ℝ=>x^j*field z A x*field z B x) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ),x^j*field z A x*field z B x)=cost z A B j := by
  refine ⟨?_,finite_product_moment zp A B a0 b0 j⟩
  have Q:= (finite_field_l2 zp B b0 0)
  simp only [pow_zero,one_mul] at Q
  exact memLp_one_iff_integrable.mp ((finite_field_l2 zp A a0 j).fun_mul (r:=1) Q)

theorem affine_square {z:ℂ} (zp:0<z.re) (A B:RitzCoeffs) (a0:A 0 0=0) (b0:B 0 0=0) :
    (∫ x in Ioi (0:ℝ),(field z A x+x*field z B x)^2)=cost z A A 0+2*cost z A B 1+cost z B B 2 := by
  let f:=fun (C D:RitzCoeffs) (j:ℕ) (x:ℝ)=>x^j*field z C x*field z D x
  have split (x:ℝ):(field z A x+x*field z B x)^2=f A A 0 x+2*f A B 1 x+f B B 2 x:=by dsimp only [f];ring
  obtain ⟨i0,h0⟩:=cost_integral zp A A a0 a0 0
  obtain ⟨i1,h1⟩:=cost_integral zp A B a0 b0 1
  obtain ⟨i2,h2⟩:=cost_integral zp B B b0 b0 2
  change IntegrableOn (f A A 0) (Ioi 0) volume at i0
  change IntegrableOn (f A B 1) (Ioi 0) volume at i1
  change IntegrableOn (f B B 2) (Ioi 0) volume at i2
  have i01:IntegrableOn (fun x=>f A A 0 x+2*f A B 1 x) (Ioi 0) volume:=i0.add (i1.const_mul 2)
  simp_rw [split]
  rw [integral_add i01 i2,integral_add i0 (i1.const_mul 2),integral_const_mul]
  change _=cost z A A 0+2*cost z A B 1+cost z B B 2
  change (∫ x in Ioi (0:ℝ),f A A 0 x)+2*(∫ x in Ioi (0:ℝ),f A B 1 x)+(∫ x in Ioi (0:ℝ),f B B 2 x)=_
  change (∫ x in Ioi (0:ℝ),f A A 0 x)=_ at h0
  change (∫ x in Ioi (0:ℝ),f A B 1 x)=_ at h1
  change (∫ x in Ioi (0:ℝ),f B B 2 x)=_ at h2
  rw [h0,h1,h2]

theorem actual_rank_squares (ε:ℝ) (z ζ:ℂ) (zp:0<z.re) (odd:Bool) :
    let b:=shockRitzFreeRow (field z (ritzPotentialModes ε z ζ)) (field z (ritzSecondModes ε z ζ)) odd
    let A:=rankA ε z ζ odd
    let B:=rankB ε z ζ odd
    let C:=plus (dif z A) B
    let E:=dif z B
    (∫ x,(b x)^2 ∂ritzHalfMeasure)=cost z A A 0+2*cost z A B 1+cost z B B 2 ∧
    (∫ x,(deriv b x)^2 ∂ritzHalfMeasure)=cost z C C 0+2*cost z C E 1+cost z E E 2 := by
  intro b A B C E
  have a0:A 0 0=0:=by cases odd <;> simp [A,rankA,t0,t1,ritzRate]
  have b0:B 0 0=0:=by cases odd <;> simp [B,rankB,t1,ritzRate]
  have c0:C 0 0=0:=by simp [C,plus,dif,a0,b0]
  have e0:E 0 0=0:=by simp [E,dif,b0]
  constructor
  · have eq (x:ℝ):b x=field z A x+x*field z B x:=(rank_poly ε z ζ zp odd x).1
    simp_rw [eq];exact affine_square zp A B a0 b0
  · have eq (x:ℝ):deriv b x=field z C x+x*field z E x:=(rank_poly ε z ζ zp odd x).2
    simp_rw [eq];exact affine_square zp C E c0 e0
end KS.Stability.RitzFiniteFields
