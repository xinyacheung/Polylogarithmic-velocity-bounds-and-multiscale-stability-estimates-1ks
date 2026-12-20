import KS.Stability.Ritz.GramBox
open Complex Finset Set MeasureTheory Metric
namespace KS.Stability.RitzGram
open ShotIntBox RitzFiniteFields

inductive Col where | y | t | q | v
  deriving DecidableEq, Repr
noncomputable def col (ε:ℝ) (z ζ:ℂ) : Col → RitzCoeffs
  | .y => t1 ε z ζ
  | .t => t0 ε z ζ
  | .q => plus (t1 ε z ζ) (ritzSecondModes ε z ζ)
  | .v => fun n k=>ritzPotentialModes ε z ζ n k/ritzRate z n k

def box (c:Col) (n k:ℕ) : ShotIntBox :=
  if n=0 then whole 0 else
    let a:=(RitzMomentRows.storedMoment n k).q
    match c with
    | .y=>a.v2
    | .t=>(a.v3.add a.v3).add a.d1
    | .q=>a.v2.add (a.d1.mul (ritzMode n k))
    | .v=>a.v1

theorem col_zero (ε:ℝ) (z ζ:ℂ) (c:Col) : col ε z ζ c 0 0=0 := by
  cases c <;> simp [col,t0,t1,plus,ritzPotentialModes,ritzSecondModes,ritzJetCoeffs,ritzRate]
theorem box_holds {r ε:ℝ} (ep:0≤ε) (small:ε≤1/10^19) (rl:99/100≤r) (ru:r≤1) (rt:r^3+ε*r=1)
    {p:ℝ×ℝ} (hp:p∈closedBall ShotIntegerCertificate.centerP (1/10^10:ℝ)) (c:Col)
    (n:ℕ) (hn:n≤32) (k:Fin (n+1)) :
    let z:ℂ:=⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    (box c n k.val).Holds (col ε z (shotArg p) c n k.val) := by
  intro z
  by_cases h:n=0
  · subst n;have hk:k.val=0:=by omega
    simpa only [hk,box,ite_true,col_zero,Int.cast_zero] using holds_whole 0
  · let Q:=(RitzMomentRows.storedMoment n k.val).q
    have H:=(RitzMomentRows.storedMoment_checked n hn k).2.2
    simp only [h,ite_false] at H
    obtain ⟨v1,v2,v3,d1⟩:=ritz_quotients_hold ep small rl ru rt hp hn (Nat.le_of_lt_succ k.isLt) Q H.1
    have rate:=ritzMode_holds ep small rl ru rt n k.val
    let b:=ritzRate z n k.val
    have bp:0<b.re:=by
      dsimp only [b];rw [ritz_bin_rate_real _ (Nat.le_of_lt_succ k.isLt)]
      have R:0<z.re:=by change 0<r/2;linarith
      positivity
    have nz:b≠0:=by intro he;rw [he] at bp;exact lt_irrefl _ bp
    cases c with
    | y=>simpa only [box,h,ite_false,col,t1,z,Q] using v2
    | v=>simpa only [box,h,ite_false,col,z,Q] using v1
    | t=>
      simp only [box,h,ite_false,col,t0,two_mul]
      exact holds_add (holds_add v3 v3) d1
    | q=>
      simp only [box,h,ite_false,col,plus,t1]
      apply holds_add v2
      have K:=holds_mul d1 rate
      change ((RitzMomentRows.storedMoment n k.val).q.d1.mul (ritzMode n k.val)).Holds (ritzSecondModes ε z (shotArg p) n k.val/b*b) at K
      rwa [div_mul_cancel₀ _ nz] at K

theorem pair_major (a b c d:ℂ) (j:ℕ) (hp:5≤b.re+d.re) :
    |pairMoment a b c d j|≤(j.factorial:ℝ)/5^(j+1)*(‖a‖*‖c‖) := by
  have E (A B:ℂ) (p:5≤B.re) : |(A*(j.factorial:ℂ)/B^(j+1)).re|≤‖A‖*(j.factorial:ℝ)/5^(j+1) := by
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_div,norm_mul,Complex.norm_natCast,norm_pow]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    apply pow_le_pow_left₀ (by norm_num)
    exact p.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have pos:=E (a*c) (b+d) hp
  have neg:=E (a*starRingEnd ℂ c) (b+starRingEnd ℂ d) (by simpa only [Complex.add_re,Complex.conj_re] using hp)
  unfold pairMoment
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (div_le_div_of_nonneg_right ((abs_add_le ..).trans (add_le_add pos neg)) (by norm_num)).trans
  simp only [norm_mul,Complex.norm_conj];apply le_of_eq;ring
end KS.Stability.RitzGram
