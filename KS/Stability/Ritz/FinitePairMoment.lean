import KS.Stability.Ritz.FiniteRankData
open Complex Finset Set MeasureTheory
namespace KS.Stability.RitzFiniteFields

noncomputable def pairMoment (a b c d:ℂ) (j:ℕ) : ℝ :=
  ((a*c*(j.factorial:ℂ)/(b+d)^(j+1)).re+
   (a*(starRingEnd ℂ c)*(j.factorial:ℂ)/(b+starRingEnd ℂ d)^(j+1)).re)/2

private theorem weighted_eval (a b:ℂ) (bp:0<b.re) (j:ℕ) :
    IntegrableOn (fun x:ℝ=>x^j*(a*Complex.exp (-b*x)).re) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ),x^j*(a*Complex.exp (-b*x)).re)=(a*(j.factorial:ℂ)/b^(j+1)).re := by
  let f:=fun x:ℝ=>a*ritzLaplace b j x
  have I : IntegrableOn f (Ioi 0) volume := (ritz_laplace_integrable bp j).const_mul _
  have E (x:ℝ):(f x).re=x^j*(a*Complex.exp (-b*x)).re:=by
    dsimp only [f,ritzLaplace];rw [mul_left_comm,←Complex.ofReal_pow,Complex.re_ofReal_mul]
  have F:(∫ x in Ioi (0:ℝ),f x)=a*((j.factorial:ℂ)/b^(j+1)):=by
    dsimp only [f];rw [integral_const_mul,ritz_laplace_moment bp]
  refine ⟨I.re.congr_fun (fun x _=>E x) measurableSet_Ioi,?_⟩
  have H:=integral_re (𝕜:=ℂ) I
  change (∫ x in Ioi (0:ℝ),(f x).re)=(∫ x in Ioi (0:ℝ),f x).re at H
  simp_rw [E] at H;rw [F] at H
  exact H.trans (congrArg Complex.re (by ring))

theorem pair_moment (a b c d:ℂ) (bp:0<b.re) (dp:0<d.re) (j:ℕ) :
    let f:=fun x:ℝ=>x^j*(a*Complex.exp (-b*x)).re*(c*Complex.exp (-d*x)).re
    IntegrableOn f (Ioi 0) ∧ (∫ x in Ioi (0:ℝ),f x) = pairMoment a b c d j := by
  intro f
  let sc:=starRingEnd ℂ c
  let sd:=starRingEnd ℂ d
  let P:=fun A B:ℂ=>fun x:ℝ=>A*Complex.exp (-B*x)
  have plus (A B C D:ℂ) (x:ℝ):P A B x*P C D x=P (A*C) (B+D) x:=by
    unfold P
    rw [show -(B+D)*(x:ℂ)= -B*x+(-D)*x by ring,Complex.exp_add];ring
  have conjP (x:ℝ):starRingEnd ℂ (P c d x)=P sc sd x:=by
    dsimp only [P,sc,sd];rw [map_mul,←Complex.exp_conj,map_mul,map_neg,Complex.conj_ofReal]
  have re_prod (u v:ℂ):u.re*v.re=((u*v).re+(u*starRingEnd ℂ v).re)/2:=by
    simp [Complex.mul_re]
  let u:=fun x:ℝ=>x^j*(P (a*c) (b+d) x).re
  let v:=fun x:ℝ=>x^j*(P (a*sc) (b+sd) x).re
  have point (x:ℝ):f x=(1/2:ℝ)*(u x+v x):=by
    change x^j*(P a b x).re*(P c d x).re=_
    rw [mul_assoc,re_prod,conjP,plus,plus]
    dsimp only [u,v];ring
  obtain ⟨iu,eu⟩:=weighted_eval (a*c) (b+d) (by change 0<b.re+d.re;linarith) j
  obtain ⟨iv,ev⟩:=weighted_eval (a*sc) (b+sd) (by change 0<b.re+d.re;linarith) j
  change IntegrableOn u (Ioi 0) volume at iu
  change IntegrableOn v (Ioi 0) volume at iv
  change (∫ x in Ioi (0:ℝ),u x)=_ at eu
  change (∫ x in Ioi (0:ℝ),v x)=_ at ev
  have I:IntegrableOn (fun x=>(1/2:ℝ)*(u x+v x)) (Ioi 0) volume := (iu.add iv).const_mul _
  refine ⟨I.congr_fun (fun x _=>(point x).symm) measurableSet_Ioi,?_⟩
  simp_rw [point]
  rw [integral_const_mul,integral_add iu iv,eu,ev]
  dsimp only [pairMoment,sc,sd];ring

/-- The two complex terms remain separate until both are integrated. -/
theorem finite_product_moment {z:ℂ} (zp:0<z.re) (A B:RitzCoeffs) (a0:A 0 0=0) (b0:B 0 0=0) (j:ℕ) :
    (∫ x in Ioi (0:ℝ),x^j*field z A x*field z B x)=
    ∑ n∈range 33,∑ k:Fin (n+1),∑ m∈range 33,∑ l:Fin (m+1),
      pairMoment (A n k.val) (ritzRate z n k.val) (B m l.val) (ritzRate z m l.val) j := by
  let f:=fun (n:ℕ) (k:Fin (n+1)) (m:ℕ) (l:Fin (m+1)) (x:ℝ)=>x^j*mode z A n k.val x*mode z B m l.val x
  have single (n:ℕ) (k:Fin (n+1)) (m:ℕ) (l:Fin (m+1)) :
      IntegrableOn (f n k m l) (Ioi 0) volume ∧
      (∫ x in Ioi (0:ℝ),f n k m l x)=pairMoment (A n k.val) (ritzRate z n k.val) (B m l.val) (ritzRate z m l.val) j := by
    by_cases hn:n=0
    · subst n;have hk:k.val=0:=by omega
      simp [f,mode,a0,pairMoment]
    by_cases hm:m=0
    · subst m;have hl:l.val=0:=by omega
      simp [f,mode,b0,pairMoment]
    apply pair_moment
    · rw [ritz_bin_rate_real _ (Nat.le_of_lt_succ k.isLt)];positivity
    · rw [ritz_bin_rate_real _ (Nat.le_of_lt_succ l.isLt)];positivity
  have ints n k m (l:Fin (m+1)) := (single n k m l).1
  have tot (x:ℝ):x^j*field z A x*field z B x=∑ n∈range 33,∑ k:Fin (n+1),∑ m∈range 33,∑ l:Fin (m+1),f n k m l x:=by
    have I (C:RitzCoeffs):field z C x=∑ n∈range 33,∑ k:Fin (n+1),mode z C n k.val x:=by simp only [field,ritzFiniteEval,mode,Complex.re_sum]
    rw [I A,Finset.mul_sum,Finset.sum_mul]
    apply sum_congr rfl;intro n _
    rw [Finset.mul_sum,Finset.sum_mul]
    apply sum_congr rfl;intro k _
    rw [I B,Finset.mul_sum]
    apply sum_congr rfl;intro m _
    rw [Finset.mul_sum]
  simp_rw [tot]
  rw [integral_finsetSum]
  · apply sum_congr rfl;intro n _
    rw [integral_finsetSum]
    · apply sum_congr rfl;intro k _
      rw [integral_finsetSum]
      · apply sum_congr rfl;intro m _
        rw [integral_finsetSum _ (fun l _=>ints n k m l)]
        exact sum_congr rfl (fun l _=>(single n k m l).2)
      · intro m _;exact integrable_finsetSum _ (fun l _=>ints n k m l)
    · intro k _;exact integrable_finsetSum _ (fun m _=>integrable_finsetSum _ (fun l _=>ints n k m l))
  · intro n _;exact integrable_finsetSum _ (fun k _=>integrable_finsetSum _ (fun m _=>integrable_finsetSum _ (fun l _=>ints n k m l)))
end KS.Stability.RitzFiniteFields
