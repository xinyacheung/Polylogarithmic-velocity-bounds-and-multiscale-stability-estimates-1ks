import KS.Stability.Ritz.GramColumns
import KS.Stability.Ritz.ModeLedgerMass
open Finset Complex Metric
namespace KS.Stability.RitzGram
open RitzFiniteFields ShotIntBox

theorem two_decay {z:ℂ} (rz:49/100≤z.re) (A:RitzCoeffs) (a0:A 0 0=0) {a b:ℝ}
    (one:(∑ k:Fin 2,‖A 1 k.val‖)≤a) (all:(∑ n∈range 33,∑ k:Fin (n+1),‖A n k.val‖)≤b) (x:ℝ) (xp:0≤x) :
    |field z A x|≤a*Real.exp (-(49/100)*x)+b*Real.exp (-(98/100)*x) := by
  let d:=Real.exp (-(49/100)*x)
  let e:=Real.exp (-(98/100)*x)
  have dn:0≤d:=(Real.exp_pos _).le
  have en:0≤e:=(Real.exp_pos _).le
  have cap (n:ℕ) (k:Fin (n+1)) :
      ‖A n k.val*Complex.exp (-ritzRate z n k.val*x)‖≤(if n=1 then ‖A n k.val‖*d else 0)+‖A n k.val‖*e := by
    by_cases zero:n=0
    · subst n;have hk:k.val=0:=by omega
      simp [a0]
    rw [norm_mul,Complex.norm_exp]
    have eq:(-ritzRate z n k.val*(x:ℂ)).re = -(n*z.re)*x := by
      simp [Complex.mul_re,ritz_bin_rate_real _ (Nat.le_of_lt_succ k.isLt)]
    rw [eq];by_cases h:n=1
    · subst n;simp only [ite_true,Nat.cast_one,one_mul]
      apply le_add_of_le_of_nonneg _ (mul_nonneg (norm_nonneg _) en)
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _);apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (neg_le_neg rz) xp
    · simp only [h,ite_false,zero_add]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _);apply Real.exp_le_exp.mpr;apply mul_le_mul_of_nonneg_right _ xp
      have hn:(2:ℝ)≤n:=by exact_mod_cast (show 2≤n by omega)
      linarith only [mul_le_mul hn rz (by norm_num : (0:ℝ)≤49/100) (Nat.cast_nonneg n)]
  have out := (Complex.abs_re_le_norm (ritzFiniteEval z A x)).trans (norm_sum_le ..)
  apply out.trans
  calc (∑ n∈range 33,‖∑ k:Fin (n+1),A n k.val*Complex.exp (-ritzRate z n k.val*x)‖)
      ≤∑ n∈range 33,∑ k:Fin (n+1),((if n=1 then ‖A n k.val‖*d else 0)+‖A n k.val‖*e) :=
        sum_le_sum (fun n _=>(norm_sum_le ..).trans (sum_le_sum (fun k _=>cap n k)))
    _ = (∑ k:Fin 2,‖A 1 k.val‖)*d+(∑ n∈range 33,∑ k:Fin (n+1),‖A n k.val‖)*e := by
      simp only [sum_add_distrib,←sum_mul]
      congr 1
      have I (n:ℕ):(∑ k:Fin (n+1),if n=1 then ‖A n k.val‖*d else 0)=if n=1 then (∑ k:Fin 2,‖A 1 k.val‖)*d else 0 := by
        by_cases h:n=1
        · subst n;simp only [ite_true,sum_mul]
        · simp [h]
      simp_rw [I];simp
    _ ≤ _ :=add_le_add (mul_le_mul_of_nonneg_right one dn) (mul_le_mul_of_nonneg_right all en)

def firstBox (a:Bool) (k:ℕ) :=
  let q:=(RitzMomentRows.storedMoment 1 k).q
  (if a then q.d1 else q.v1).mul (ritzMode 1 k)

theorem first_bounds :
    4*((firstBox false 0).upper+(firstBox false 1).upper)≤shotScale ∧
    (firstBox true 0).upper+(firstBox true 1).upper≤2*shotScale := by constructor <;> decide +kernel

theorem potential_envelopes {r ε:ℝ} (ep:0≤ε) (small:ε≤1/10^19) (rl:99/100≤r) (ru:r≤1) (rt:r^3+ε*r=1)
    {p:ℝ×ℝ} (hp:p∈closedBall ShotIntegerCertificate.centerP (1/10^10:ℝ)) :
    let z:ℂ:=⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    let V:=field z (ritzPotentialModes ε z (shotArg p))
    let D:=field z (ritzSecondModes ε z (shotArg p))
    ∀ x:ℝ,0≤x→|V x|≤(1/4)*Real.exp (-(49/100)*x)+5500*Real.exp (-(98/100)*x) ∧
      |D x|≤2*Real.exp (-(49/100)*x)+400*Real.exp (-(98/100)*x) := by
  intro z V D
  let A:=ritzPotentialModes ε z (shotArg p)
  let B:=ritzSecondModes ε z (shotArg p)
  have rz:49/100≤z.re:=by change 49/100≤r/2;linarith
  have hz:=Complex.sq_norm z
  change ‖z‖^2=r/2*(r/2)+(Real.sqrt (3*r^2+4*ε)/2)*(Real.sqrt (3*r^2+4*ε)/2) at hz
  have cap:‖z‖≤101/100:=by
    nlinarith only [hz,Real.sq_sqrt (show 0≤3*r^2+4*ε by positivity),small,
      mul_nonneg (sub_nonneg.mpr ru) (show 0≤1+r by linarith),norm_nonneg z]
  have first (k:Fin 2): (firstBox false k.val).Holds (A 1 k.val) ∧ (firstBox true k.val).Holds (B 1 k.val) := by
    have H:=(RitzMomentRows.storedMoment_checked 1 (by decide) k).2.2
    simp only [one_ne_zero,ite_false] at H
    obtain ⟨v1,_,_,d1⟩:=ritz_quotients_hold ep small rl ru rt hp (by decide:1≤32) (Nat.le_of_lt_succ k.isLt) _ H.1
    have b:=ritzMode_holds ep small rl ru rt 1 k.val
    have nz:ritzRate z 1 k.val≠0:=by
      intro h;have hi:=ritz_bin_rate_real z (Nat.le_of_lt_succ k.isLt)
      rw [h] at hi;simp only [Complex.zero_re,Nat.cast_one,one_mul] at hi;linarith
    have a1:=holds_mul v1 b;have a2:=holds_mul d1 b
    change (firstBox false k.val).Holds (A 1 k.val/ritzRate z 1 k.val*ritzRate z 1 k.val) at a1
    change (firstBox true k.val).Holds (B 1 k.val/ritzRate z 1 k.val*ritzRate z 1 k.val) at a2
    rw [div_mul_cancel₀ _ nz] at a1 a2;exact ⟨a1,a2⟩
  have scale:0<(shotScale:ℝ):=by exact_mod_cast shot_scale_pos
  have ffA:(∑ k:Fin 2,‖A 1 k.val‖)≤1/4:=by
    rw [Fin.sum_univ_two]
    have h0:=(norm_bounds (first 0).1).2;have h1:=(norm_bounds (first 1).1).2
    have f:4*((firstBox false 0).upper+(firstBox false 1).upper:ℝ)≤shotScale:=by exact_mod_cast first_bounds.1
    change shotScale*‖A 1 0‖≤((firstBox false 0).upper:ℝ) at h0
    change shotScale*‖A 1 1‖≤((firstBox false 1).upper:ℝ) at h1
    change ‖A 1 0‖+‖A 1 1‖≤1/4
    nlinarith only [h0,h1,f,mul_pos scale (show (0:ℝ)<1 by norm_num)]
  have ffD:(∑ k:Fin 2,‖B 1 k.val‖)≤2:=by
    rw [Fin.sum_univ_two]
    have h0:=(norm_bounds (first 0).2).2;have h1:=(norm_bounds (first 1).2).2
    have f:((firstBox true 0).upper+(firstBox true 1).upper:ℝ)≤2*shotScale:=by exact_mod_cast first_bounds.2
    change shotScale*‖B 1 0‖≤((firstBox true 0).upper:ℝ) at h0
    change shotScale*‖B 1 1‖≤((firstBox true 1).upper:ℝ) at h1
    change ‖B 1 0‖+‖B 1 1‖≤2
    nlinarith only [h0,h1,f,mul_pos scale (show (0:ℝ)<1 by norm_num)]
  have v0:A 0 0=0:=by simp [A,ritzPotentialModes,ritzJetCoeffs,ritzRate]
  have d0:B 0 0=0:=by simp [B,ritzSecondModes,ritzJetCoeffs,ritzRate]
  have dom (n:ℕ) (hn:n<33) (k:Fin (n+1)):‖A n k.val‖≤33^2*‖A n k.val/ritzRate z n k.val^2‖ ∧ ‖B n k.val‖≤33*‖B n k.val/ritzRate z n k.val‖ := by
    let b:=ritzRate z n k.val
    by_cases h:n=0
    · subst n;have hk:k.val=0:=by omega
      simp [v0,d0]
    have bp:0<b.re:=by
      dsimp only [b];rw [ritz_bin_rate_real _ (Nat.le_of_lt_succ k.isLt)]
      exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero h) (by linarith)
    have nz:b≠0:=by intro he;rw [he] at bp;exact lt_irrefl _ bp
    have N:(n:ℝ)≤32:=by exact_mod_cast (show n≤32 by omega)
    have rb:‖b‖≤33:=(ritz_bin_rate_norm z (Nat.le_of_lt_succ k.isLt) cap).trans (by linarith only [N])
    constructor
    · have eq:‖A n k.val/b^2‖*‖b‖^2=‖A n k.val‖:=by rw [←norm_pow,←norm_mul,div_mul_cancel₀ _ (pow_ne_zero _ nz)]
      rw [←eq];exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) rb 2) (norm_nonneg _)).trans_eq (mul_comm ..)
    · have eq:‖B n k.val/b‖*‖b‖=‖B n k.val‖:=by rw [←norm_mul,div_mul_cancel₀ _ nz]
      rw [←eq];exact (mul_le_mul_of_nonneg_left rb (norm_nonneg _)).trans_eq (mul_comm ..)
  have sumsA:=RitzModeLedger.physical_quotient_mass ep small rl ru rt hp false
  have sumsB:=RitzModeLedger.physical_quotient_mass ep small rl ru rt hp true
  have sB:(∑ n∈range 33,∑ k:Fin (n+1),‖B n k.val/ritzRate z n k.val‖)≤12:=by
    apply le_trans _ sumsB
    exact sum_le_sum (fun n _=>sum_le_sum (fun k _=>le_add_of_nonneg_left (by positivity)))
  have totA:(∑ n∈range 33,∑ k:Fin (n+1),‖A n k.val‖)≤5500:=by
    apply le_trans (sum_le_sum (fun n hn=>sum_le_sum (fun k _=>(dom n (mem_range.mp hn) k).1))) _
    simp only [←mul_sum]
    change (33:ℝ)^2*(_ : ℝ)≤5500
    linarith only [show (∑ n∈range 33,∑ k:Fin (n+1),‖A n k.val/ritzRate z n k.val^2‖)≤5 from sumsA]
  have totD:(∑ n∈range 33,∑ k:Fin (n+1),‖B n k.val‖)≤400:=by
    apply le_trans (sum_le_sum (fun n hn=>sum_le_sum (fun k _=>(dom n (mem_range.mp hn) k).2))) _
    simp only [←mul_sum];linarith only [sB]
  intro x xp
  exact ⟨two_decay rz A v0 ffA totA x xp,two_decay rz B d0 ffD totD x xp⟩
end KS.Stability.RitzGram
