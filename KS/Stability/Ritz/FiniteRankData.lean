import KS.Stability.Ritz.FinitePhysicalTails
open Complex MeasureTheory Set Finset
namespace KS.Stability.RitzFiniteFields

theorem finite_scalar (ε:ℝ) (z ζ:ℂ) (zp:0<z.re) (odd:Bool) :
    let V:=field z (ritzPotentialModes ε z ζ)
    let D:=field z (ritzSecondModes ε z ζ)
    shockRitzFreeScalar V D odd = ∑ n∈range 33,∑ k:Fin (n+1),
      let a:=ritzPotentialModes ε z ζ n k.val
      let d:=ritzSecondModes ε z ζ n k.val
      let b:=ritzRate z n k.val
      if odd then (a/b^3+a/b^3+d/b).re else (a/b).re := by
  intro V D
  have v0:ritzPotentialModes ε z ζ 0 0=0:=by simp [ritzPotentialModes,ritzJetCoeffs,ritzRate]
  cases odd
  · have H:=finite_tail_real zp _ v0 0 0
    simp only [tail,sub_zero,pow_zero,one_mul] at H
    simp only [shockRitzFreeScalar,Bool.false_eq_true,ite_false,mul_zero,pow_zero,mul_one,add_zero]
    rw [H]
    simp only [field,ritzFiniteEval,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one,Complex.re_sum]
    apply sum_congr rfl;intro n _;apply sum_congr rfl;intro k _
    by_cases h:n=0
    · subst n;have hk:k.val=0:=by omega
      simp [v0,ritzTailCoeffs]
    · simp [ritzTailCoeffs,h]
  · have H:field z (t0 ε z ζ) 0=tail V 2 0+tail D 0 0:=(finite_tail_fields ε z ζ zp 0).1
    simp only [tail,sub_zero,pow_zero,one_mul] at H
    simp only [shockRitzFreeScalar,ite_true,mul_one]
    rw [show (∫ x in Ioi (0:ℝ),V x*x^2)=(∫ x in Ioi (0:ℝ),x^2*V x) from integral_congr_ae (Filter.Eventually.of_forall fun x=>mul_comm _ _),←H]
    simp only [field,ritzFiniteEval,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one,Complex.re_sum,t0,two_mul]

private theorem laplace_l2 {b:ℂ} (hb:0<b.re) (j:ℕ) :
    MemLp (ritzLaplace b j) 2 ritzHalfMeasure := by
  have c:Continuous (ritzLaplace b j):=by unfold ritzLaplace;fun_prop
  apply (memLp_two_iff_integrable_sq_norm c.aestronglyMeasurable).2
  have B:0<(2*b.re:ℝ):=by positivity
  have H:=integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=((j*2:ℕ):ℝ)) (b:=2*b.re)
    (lt_of_lt_of_le (by norm_num : (-1:ℝ)<0) (Nat.cast_nonneg _)) (by norm_num) B
  apply H.congr_fun _ measurableSet_Ioi
  intro x hx
  dsimp only
  rw [ritz_laplace_norm b j hx.le,mul_pow,←Real.exp_nat_mul,←pow_mul]
  simp only [Real.rpow_natCast,Real.rpow_one,Nat.cast_ofNat]
  congr 2;ring

theorem finite_field_l2 {z:ℂ} (zp:0<z.re) (A:RitzCoeffs) (a0:A 0 0=0) (j:ℕ) :
    MemLp (fun x:ℝ=>x^j*field z A x) 2 ritzHalfMeasure := by
  have I (n:ℕ) (k:Fin (n+1)) :
      MemLp (fun x:ℝ=>x^j*mode z A n k.val x) 2 ritzHalfMeasure := by
    by_cases h:n=0
    · subst n;have hk:k.val=0:=by omega
      simpa only [mode,hk,a0,zero_mul,Complex.zero_re,mul_zero] using (MemLp.zero' (ε:=ℝ) (p:=2) (μ:=ritzHalfMeasure))
    · have R : 0<(ritzRate z n k.val).re := by
        rw [ritz_bin_rate_real _ (Nat.le_of_lt_succ k.isLt)];positivity
      have K:MemLp (fun x:ℝ=>A n k.val*ritzLaplace (ritzRate z n k.val) j x) 2 ritzHalfMeasure :=
        (laplace_l2 R j).const_mul _
      apply (memLp_congr_ae ?_).mp (Complex.reCLM.comp_memLp' K)
      filter_upwards with x
      change (A n k.val*((x:ℂ)^j*Complex.exp _)).re=x^j*(A n k.val*Complex.exp _).re
      rw [mul_left_comm,←Complex.ofReal_pow,Complex.re_ofReal_mul]
  simp only [field,ritzFiniteEval,Complex.re_sum,mul_sum]
  exact memLp_finsetSum _ (fun n _=>memLp_finsetSum _ (fun k _=>I n k))

theorem finite_rank_l2 (ε:ℝ) (z ζ:ℂ) (zp:0<z.re) (odd:Bool) :
    MemLp (shockRitzFreeRow (field z (ritzPotentialModes ε z ζ)) (field z (ritzSecondModes ε z ζ)) odd) 2 ritzHalfMeasure := by
  have y0:t1 ε z ζ 0 0=0:=by simp [t1,ritzRate]
  have t0z:t0 ε z ζ 0 0=0:=by simp [t0,ritzRate]
  cases odd
  · have h:=finite_field_l2 zp _ y0 0
    simp only [pow_zero,one_mul] at h
    exact (memLp_congr_ae (Filter.Eventually.of_forall fun x=>(finite_rank_fields ε z ζ zp x false).symm)).mp h
  · have a:=finite_field_l2 zp _ t0z 0
    have b:=finite_field_l2 zp _ y0 1
    simp only [pow_zero,one_mul] at a
    simp only [pow_one] at b
    exact (memLp_congr_ae (Filter.Eventually.of_forall fun x=>(finite_rank_fields ε z ζ zp x true).symm)).mp (a.add b)
end KS.Stability.RitzFiniteFields
