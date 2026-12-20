import KS.Stability.Ritz.FiniteRankNorm
import KS.Stability.Ritz.ModeLedgerMass
import KS.Stability.Ritz.SpaceMoments
open Complex Set MeasureTheory Finset Metric
namespace KS.Stability.RitzGram
open RitzFiniteFields

theorem finite_exp_rate {z:ℂ} (rz:49/100≤z.re) (A:RitzCoeffs) (a0:A 0 0=0) (x:ℝ) (hx:0≤x) :
    |field z A x| ≤ (∑ n∈range 33,∑ k:Fin (n+1),‖A n k.val‖)*decay (49/100) x := by
  let d:=decay (49/100) x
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
      nlinarith only [rz,mul_nonneg (sub_nonneg.mpr hp) (show 0≤z.re by linarith)]
  apply (Complex.abs_re_le_norm _).trans
  unfold ritzFiniteEval;apply (norm_sum_le ..).trans
  simp only [sum_mul]
  apply sum_le_sum;intro n _
  exact (norm_sum_le ..).trans (sum_le_sum (fun k _=>one n k))

theorem actual_space_rank_tail {r ε:ℝ} (ep:0≤ε) (small:ε≤1/10^19) (rl:99/100≤r) (ru:r≤1) (rt:r^3+ε*r=1)
    {p:ℝ×ℝ} (hp:p∈closedBall ShotIntegerCertificate.centerP (1/10^10:ℝ)) (odd:Bool) :
    let z:ℂ:=⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    let V:=field z (ritzPotentialModes ε z (shotArg p))
    let D:=field z (ritzSecondModes ε z (shotArg p))
    let b:=shockRitzFreeRow V D odd
    Real.sqrt (∫ x in Ioi (32:ℝ),(b x)^2)≤0.00004 := by
  intro z V D b
  let ζ:=shotArg p
  have rz:49/100≤z.re:=by change 49/100≤r/2;linarith
  have zp:0<z.re:=by linarith
  have capT:(∑ n∈range 33,∑ k:Fin (n+1),‖t0 ε z ζ n k.val‖)≤12:=by
    apply le_trans _ (RitzModeLedger.physical_quotient_mass ep small rl ru rt hp true)
    apply sum_le_sum;intro n _;apply sum_le_sum;intro k _
    unfold t0;exact (norm_add_le ..).trans_eq (by rw [norm_mul];norm_num [z,ζ])
  have capY:(∑ n∈range 33,∑ k:Fin (n+1),‖t1 ε z ζ n k.val‖)≤5:=RitzModeLedger.physical_quotient_mass ep small rl ru rt hp false
  let F:=fun x:ℝ=>(12+5*x)*decay (49/100) x
  have cap (x:ℝ) (hx:0≤x): |b x|≤F x:=by
    have H:=finite_exp_rate rz (t0 ε z ζ) (by simp [t0,ritzRate]) x hx
    have K:=finite_exp_rate rz (t1 ε z ζ) (by simp [t1,ritzRate]) x hx
    have dp:0≤decay (49/100) x:=(Real.exp_pos _).le
    have TT:=H.trans (mul_le_mul_of_nonneg_right capT dp)
    have YY:=K.trans (mul_le_mul_of_nonneg_right capY dp)
    rw [show b x=(if odd then field z (t0 ε z ζ) x+x*field z (t1 ε z ζ) x else field z (t1 ε z ζ) x) from finite_rank_fields ε z ζ zp x odd]
    cases odd
    · simp only [Bool.false_eq_true,ite_false];dsimp only [F];nlinarith only [YY,dp,mul_nonneg hx dp]
    · simp only [ite_true];apply (abs_add_le ..).trans
      rw [abs_mul,abs_of_nonneg hx];dsimp only [F];nlinarith only [TT,mul_le_mul_of_nonneg_left YY hx]
  let d:=decay (98/100)
  let g:=fun (j:ℕ) (x:ℝ)=>x^j*d x
  have L (j:Fin 4):IntegrableOn (g j.val) (Ioi 32) volume ∧ (∫ x in Ioi (32:ℝ),g j.val x)=d 32*shiftedPoly (98/100) j.val:=finite_edge_moment (by norm_num) j
  have split (x:ℝ):F x^2=144*g 0 x+120*g 1 x+25*g 2 x:=by
    have E:decay (49/100) x^2=d x:=by dsimp only [decay,d];rw [←Real.exp_nat_mul];congr 1;push_cast;ring
    dsimp only [F];rw [mul_pow,E];dsimp only [g];ring
  have i0:IntegrableOn (fun x=>144*g 0 x) (Ioi 32) volume:=(L 0).1.const_mul 144
  have i1:IntegrableOn (fun x=>120*g 1 x) (Ioi 32) volume:=(L 1).1.const_mul 120
  have i2:IntegrableOn (fun x=>25*g 2 x) (Ioi 32) volume:=(L 2).1.const_mul 25
  have i01:IntegrableOn (fun x=>144*g 0 x+120*g 1 x) (Ioi 32) volume:=i0.add i1
  have IF:IntegrableOn (fun x=>F x^2) (Ioi 32) volume:=(i01.add i2).congr_fun (fun x _=>(split x).symm) measurableSet_Ioi
  have Z (j:Fin 4):(∫ x in Ioi (32:ℝ),g j.val x)=d 32*shiftedPoly (98/100) j.val:=(L j).2
  have e: d 32≤(1/5000000)^2:=edge_decay.2.1
  have eval:(∫ x in Ioi (32:ℝ),F x^2)≤0.00004^2:=by
    simp_rw [split]
    rw [integral_add i01 i2,integral_add i0 i1]
    simp_rw [integral_const_mul]
    rw [show (∫ x in Ioi (32:ℝ),g 0 x)=_ from Z 0,show (∫ x in Ioi (32:ℝ),g 1 x)=_ from Z 1,show (∫ x in Ioi (32:ℝ),g 2 x)=_ from Z 2]
    change 144*(d 32*shiftedPoly (98/100) 0)+120*(d 32*shiftedPoly (98/100) 1)+25*(d 32*shiftedPoly (98/100) 2)≤0.00004^2
    norm_num [shiftedPoly,factor,Nat.factorial]
    linarith only [e]
  have bi:=finite_rank_l2 ε z ζ zp odd
  have ib:IntegrableOn (fun x=>(b x)^2) (Ioi 32) volume:=bi.integrable_sq.mono_measure
    (Measure.restrict_mono_set (μ:=volume) (show Ioi (32:ℝ)⊆Ioi 0 from Ioi_subset_Ioi (by norm_num : (0:ℝ)≤32)))
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num,(integral_mono_ae ib IF ?_).trans eval⟩
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(32:ℝ)))] with x hx
  exact sq_le_sq' (by linarith only [(abs_le.mp (cap x (by linarith only [show 32<x from hx]))).1]) (abs_le.mp (cap x (by linarith only [show 32<x from hx]))).2
end KS.Stability.RitzGram
