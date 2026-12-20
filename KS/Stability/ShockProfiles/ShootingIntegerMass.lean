import KS.Stability.ShockProfiles.ShootingIntegerDomain
import KS.Stability.ShockProfiles.ShootingTailGain
open Finset
set_option cbv.maxSteps 50000000
namespace KS.Stability.ShotIntegerCertificate
open ShotIntBox
def massTest (n : ℕ) : Bool :=
  let den : ℤ:=if n<9 then 32 else 1000
  decide (den*(5:ℤ)^n*((List.finRange (n+2)).map (fun k=>(table n k.val).upper)).sum≤shotScale*2^(n+1))
set_option maxHeartbeats 6000000 in
theorem checkedMass (n : ℕ) (lo : 6≤n) (hi : n<15) : massTest n=true := by
  interval_cases n <;> decide_cbv
theorem shot_root_unique {ε r s : ℝ} (ep : 0≤ε) (rp : 0≤r) (sp : 0≤s)
    (rt : r^3+ε*r=1) (st : s^3+ε*s=1) : r=s := by
  rcases lt_trichotomy r s with h|h|h
  · have H:=pow_lt_pow_left₀ h rp (by decide : (3:ℕ)≠0)
    linarith only [H,rt,st,mul_le_mul_of_nonneg_left h.le ep]
  · exact h
  · have H:=pow_lt_pow_left₀ h sp (by decide : (3:ℕ)≠0)
    linarith only [H,rt,st,mul_le_mul_of_nonneg_left h.le ep]
theorem certified_mass_gain {ε r : ℝ} (ep : 0≤ε) (small : ε≤1/100)
    (rl : 99/100≤r) (rt : r^3+ε*r=1) :
    let u : ℂ:=⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    (∀ n<15,∀ k : Fin (n+2),(table n k.val).Holds (shockCoefficients ε u n k)) →
    (∀ n,shockRowMass (shockCoefficients ε u) n≤(1/5:ℝ)^n) →
    ∀ n, 15≤n → shockRowMass (shockCoefficients ε u) n≤(1/1000)*(1/5:ℝ)^n := by
  intro u tab coarse
  let A:=shockRowMass (shockCoefficients ε u)
  have nn (n : ℕ) : 0≤A n := by dsimp [A,shockRowMass];positivity
  have base (n : ℕ) (hn : n<15) : A n≤shotGain n*(1/5:ℝ)^n := by
    by_cases low : n<6
    · simpa [shotGain,low] using coarse n
    · let den : ℤ:=if n<9 then 32 else 1000
      have Q : den*(5:ℤ)^n*((List.finRange (n+2)).map (fun k=>(table n k.val).upper)).sum≤shotScale*2^(n+1) :=
        of_decide_eq_true (checkedMass n (by omega) hn)
      have eq : ((List.finRange (n+2)).map (fun k=>(table n k.val).upper)).sum=∑ k : Fin (n+2),(table n k.val).upper :=
        (Fin.sum_univ_def _).symm
      rw [eq] at Q
      have P : (0:ℝ)<shotScale := by norm_num [shotScale]
      have S := sum_le_sum (s:=univ) (fun (k : Fin (n+2)) _ => (norm_bounds (tab n hn k)).2)
      rw [←mul_sum] at S
      have cast : (den:ℝ)*(5:ℝ)^n*(∑ k : Fin (n+2),((table n k.val).upper:ℝ))≤shotScale*(2:ℝ)^(n+1) := by exact_mod_cast Q
      have dp : (0:ℝ)<den := by dsimp [den];split <;> norm_num
      have B := mul_le_mul_of_nonneg_left S (show 0≤(den:ℝ)*5^n by positivity)
      have H : ((∑ k : Fin (n+2),‖shockCoefficients ε u n k‖)*(den:ℝ)*5^n)*(shotScale:ℝ)≤
          2^(n+1)*(shotScale:ℝ) := by nlinarith only [B,cast]
      have T := (mul_le_mul_iff_left₀ P).mp H
      have gd : shotGain n=1/(den:ℝ) := by simp only [shotGain,ite_eq_right low,den];split <;> norm_num
      dsimp only [A,shockRowMass];rw [gd,div_pow,div_pow,one_pow,one_pow]
      field_simp [dp.ne'];nlinarith only [T]
  obtain ⟨s,sl,su,st,large⟩:=reverse_joint_stable_mode_denominators ep small
  have E:=shot_root_unique ep (show 0≤r by linarith) (show 0≤s by linarith) rt st
  subst s
  have all:=shot_improved_mass A nn base (by
    intro n hn
    apply shock_series_actual_mass_step ε u n (by omega)
    intro k
    have kn : k.val≤n+1:=by have:=k.isLt;omega
    have sz : k.val+(n+1-k.val)=n+1 := by omega
    have H:=large k.val (n+1-k.val) (by omega)
    rw [sz,Nat.cast_add,Nat.cast_one] at H
    change 5*((n:ℝ)+1)-5≤‖shockDen ε u n k‖ at H
    linarith only [H])
  intro n hn
  simpa [shotGain,show ¬n<6 by omega,show ¬n<9 by omega] using all n

end KS.Stability.ShotIntegerCertificate
