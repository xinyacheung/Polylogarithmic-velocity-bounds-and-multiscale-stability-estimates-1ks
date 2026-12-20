import KS.Stability.Ritz.ModeLedgerCellWeight
import KS.Stability.Ritz.ModeLedgerFixedProfile
open Set Metric
namespace KS.Stability.RitzModeLedger
open ShotIntegerCertificate RitzFiniteFields

theorem physical_shooting_range {r ε:ℝ} (ep:0≤ε) (small:ε≤1/10^19)
    (rl:99/100≤r) (ru:r≤1) (rt:r^3+ε*r=1)
    {p:ℝ×ℝ} (hp:p∈closedBall centerP (1/10^10:ℝ)) :
    let z:ℂ:=⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    let ζ:=shotArg p
    let q:=fun x=> -1+(∑' n,shockSpatialLayer ε z ζ 0 n x).re
    let U:=shockExtend (-1) q
    shotFull ε z 0 p=1 → shotFull ε z 2 p=0 → ∀ x,|U x|≤31/25 := by
  intro z ζ q U h0 h2
  obtain ⟨_,_,prof,far⟩:=qualified_profile ep small rl ru rt hp h0 h2
  obtain ⟨cell,_⟩:=physical_weight_floor ep small rl ru rt hp
  have pos (x:ℝ) (hx:0≤x):|U x|≤31/25:=by
    by_cases inner:x<32
    · let i:=⌊128*x⌋₊
      have low : (i:ℝ)≤128*x:=Nat.floor_le (by positivity)
      have high : 128*x<(i:ℝ)+1:=Nat.lt_floor_add_one _
      have hi:i<4096:=by exact_mod_cast (show (i:ℝ)<4096 by linarith)
      let A:=fun (S:ℝ→ℂ→ℂ→RitzCoeffs) y=>(ritzFiniteEval z (S ε z ζ) y).re
      let F:=RitzFiniteFields.channel ((i:ℝ)/128) (A t0) (A t1) (A wt)
      obtain ⟨a,ok,err⟩:=physical_field_error ep small rl ru rt hp ⟨i,hi⟩
      have S:=(row_transfer ⟨i,hi⟩ false a F ok err).2.2.2.1
      let l:=(ritzFiniteEval z (wt ε z ζ) ((i:ℝ)/128+1/256)).re-1/125
      change |l-ritzNominal (nominalRow false i).w|≤5/10^9 at S
      have b:=(nominal_row_bounds false ⟨i,hi⟩).2.1
      have fl:= (cell i hi).2 x ⟨by linarith,by linarith⟩
      change l≤1-3/20*(q x)^4 at fl
      have Z : 0.649≤1-3/20*(q x)^4:=by linarith only [fl,b,(abs_le.mp S).1]
      change |shockExtend (-1) q x|≤_
      rw [shockExtend,ite_eq_right (not_lt.mpr hx)]
      by_contra! h
      have pow:=pow_lt_pow_left₀ h (by norm_num : (0:ℝ)≤31/25) (by decide : (4:ℕ)≠0)
      rw [←abs_pow] at pow
      rw [abs_of_nonneg (by positivity : 0≤(q x)^4)] at pow
      linarith
    · have xx:32≤x:=le_of_not_gt inner
      have L:=Real.add_one_le_exp (x/6)
      have M : 6≤Real.exp (x/6):=by linarith
      have E : 30≤Real.exp (x/3):=by
        rw [show x/3=x/6+x/6 by ring,Real.exp_add]
        nlinarith only [mul_nonneg (sub_nonneg.mpr M) (show 0≤Real.exp (x/6)+6 by positivity)]
      have T:= (far x hx).1
      change |U x+1|≤6*Real.exp (-(1/3:ℝ)*x) at T
      rw [show -(1/3:ℝ)*x= -(x/3) by ring,Real.exp_neg] at T
      have H : 6*(Real.exp (x/3))⁻¹≤1/5 := by rw [←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)];linarith
      have b:=abs_le.mp (T.trans H)
      exact abs_le.mpr ⟨by linarith only [b.1],by linarith only [b.2]⟩
  intro x;by_cases hx:0≤x
  · exact pos x hx
  · have H:=pos (-x) (by linarith)
    rw [show U (-x)= -U x from (prof x).1,abs_neg] at H
    exact H

end KS.Stability.RitzModeLedger
