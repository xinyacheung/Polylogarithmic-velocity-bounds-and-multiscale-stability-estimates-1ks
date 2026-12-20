import KS.Stability.Ritz.FiniteRankData
import KS.Stability.Ritz.OmittedMoment
open Complex Finset Set MeasureTheory
namespace KS.Stability.RitzFiniteFields

theorem finite_exp_bound {z:ℂ} (zp:1/3≤z.re) (A:RitzCoeffs) (a0:A 0 0=0) (x:ℝ) (hx:0≤x) :
    |field z A x| ≤ (∑ n∈range 33,∑ k:Fin (n+1),‖A n k.val‖)*Real.exp (-(1/3:ℝ)*x) := by
  let d:=Real.exp (-(1/3:ℝ)*x)
  have one (n:ℕ) (k:Fin (n+1)) :
      ‖A n k.val*Complex.exp (-ritzRate z n k.val*x)‖≤‖A n k.val‖*d := by
    by_cases h:n=0
    · subst n;have hk:k.val=0:=by omega
      simp [a0]
    · have hp:1≤(n:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero h
      rw [norm_mul,Complex.norm_exp]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.neg_re,ritz_bin_rate_real _ (Nat.le_of_lt_succ k.isLt)]
      apply mul_le_mul_of_nonneg_right _ hx
      nlinarith only [zp,mul_nonneg (sub_nonneg.mpr hp) (show 0≤z.re by linarith)]
  apply (Complex.abs_re_le_norm _).trans
  unfold ritzFiniteEval
  apply (norm_sum_le ..).trans
  simp only [sum_mul]
  apply sum_le_sum;intro n _
  exact (norm_sum_le ..).trans (sum_le_sum (fun k _=>one n k))

theorem rank_norm_bound {b:ℝ→ℝ} (bm:MemLp b 2 ritzHalfMeasure)
    (bound:∀ x>0,|b x|≤12*(1+x)*Real.exp (-(1/3:ℝ)*x)) :
    Real.sqrt (∫ x,(b x)^2 ∂ritzHalfMeasure)≤48 := by
  let d:=fun x:ℝ=>Real.exp (-(2/3:ℝ)*x)
  have H (j:ℕ): IntegrableOn (fun x=>d x*x^j) (Ioi 0) ∧ (∫ x in Ioi (0:ℝ),d x*x^j)≤(j.factorial:ℝ)/(2/3)^(j+1) := by
    have Q:=shock_ritz_omitted_moment d (by dsimp only [d];fun_prop) zero_le_one (show 0<(2/3:ℝ) by norm_num)
      (fun x _=>by rw [abs_of_nonneg (Real.exp_pos _).le,one_mul]) j
    simpa only [one_mul,abs_of_pos (Real.exp_pos _),d] using Q
  have I0:IntegrableOn d (Ioi 0) volume:=by simpa only [pow_zero,mul_one] using (H 0).1
  let f:=fun x:ℝ=>144*(d x+2*(d x*x^1)+d x*x^2)
  have I:IntegrableOn f (Ioi 0) volume:=((I0.add ((H 1).1.const_mul 2)).add (H 2).1).const_mul 144
  have E:(∫ x in Ioi (0:ℝ),f x)≤48^2:=by
    unfold f
    have I01:IntegrableOn (fun a=>d a+2*(d a*a^1)) (Ioi 0) volume:=I0.add ((H 1).1.const_mul 2)
    rw [integral_const_mul,integral_add I01 (H 2).1,
      integral_add I0 ((H 1).1.const_mul 2),integral_const_mul]
    have h0:=(H 0).2;have h1:=(H 1).2;have h2:=(H 2).2
    norm_num [Nat.factorial] at h0 h1 h2 ⊢
    linarith
  have BM:= (memLp_two_iff_integrable_sq bm.aestronglyMeasurable).mp bm
  apply (Real.sqrt_le_iff).2
  refine ⟨by norm_num, (integral_mono_ae BM I ?_).trans E⟩
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with x hx
  have h:=bound x hx
  have p:0≤12*(1+x)*Real.exp (-(1/3:ℝ)*x):=by have := (show 0<x from hx);positivity
  have k:=sq_le_sq' (by linarith only [(abs_le.mp h).1]) (abs_le.mp h).2
  have de : Real.exp (-(1/3:ℝ)*x)^2=d x:=by dsimp only [d];rw [←Real.exp_nat_mul];congr 1;push_cast;ring
  change (b x)^2≤f x
  calc _≤(12*(1+x)*Real.exp (-(1/3:ℝ)*x))^2:=k
       _=f x:=by rw [mul_pow,de];unfold f;ring

theorem finite_rank_norm (ε:ℝ) (z ζ:ℂ) (zp:1/3≤z.re) (odd:Bool)
    (cap0:(∑ n∈range 33,∑ k:Fin (n+1),‖t0 ε z ζ n k.val‖)≤12)
    (cap1:(∑ n∈range 33,∑ k:Fin (n+1),‖t1 ε z ζ n k.val‖)≤5) :
    Real.sqrt (∫ s,(shockRitzFreeRow (field z (ritzPotentialModes ε z ζ)) (field z (ritzSecondModes ε z ζ)) odd s)^2 ∂ritzHalfMeasure)≤48 := by
  have pos:0<z.re:=by linarith
  apply rank_norm_bound (finite_rank_l2 ε z ζ pos odd)
  intro x hx
  let d:=Real.exp (-(1/3:ℝ)*x)
  have y:=finite_exp_bound zp (t1 ε z ζ) (by simp [t1,ritzRate]) x hx.le
  have t:=finite_exp_bound zp (t0 ε z ζ) (by simp [t0,ritzRate]) x hx.le
  have d0:0≤d:=(Real.exp_pos _).le
  have M:|field z (t0 ε z ζ) x|≤12*d:=t.trans (mul_le_mul_of_nonneg_right cap0 d0)
  have N:|field z (t1 ε z ζ) x|≤5*d:=y.trans (mul_le_mul_of_nonneg_right cap1 d0)
  rw [finite_rank_fields ε z ζ pos];cases odd
  · change |field z _ x|≤12*(1+x)*d
    linarith only [N,d0,mul_nonneg hx.le d0]
  · change |field z _ x+x*field z _ x|≤12*(1+x)*d
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg hx.le]
    linarith only [M,mul_le_mul_of_nonneg_left N hx.le,mul_nonneg hx.le d0]
end KS.Stability.RitzFiniteFields
