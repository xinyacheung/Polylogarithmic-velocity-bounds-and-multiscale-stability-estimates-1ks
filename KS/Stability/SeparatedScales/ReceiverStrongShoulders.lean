import KS.Stability.SeparatedScales.ReceiverMiddle
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- On the outer collar of the same fit, a uniform jet error and the
template tail are enough for the weak physical jet cap. The spectral H
only needs logarithmic growth, while the fitting box can be much larger. -/
theorem separated_scale_receiver_strong_shoulders {V k c B κ H ξ δ : ℝ} (V1 : 1≤V)
    (kp : 0<k) (kcap : k^3≤V) (hc : 0≤c) (bp : 0≤B) (κp : 0<κ)
    (long : (7*c/3)*Real.log V≤κ*H) (fit : δ≤V^(-(7*c/3))) (U Φ : ℝ→ℝ) (x : ℝ)
    (shoulder : H≤|k*(x-ξ)|)
    (jets : ∀ (i : ℕ), 1 ≤ i → i ≤ 4 →
      |iteratedDeriv i U x/(k^3*k^i)-iteratedDeriv i Φ (k*(x-ξ))|≤δ)
    (decay : ∀ (i : ℕ), 1 ≤ i → i ≤ 4 →
      |iteratedDeriv i Φ (k*(x-ξ))|≤B*Real.exp (-(κ*|k*(x-ξ)|))) :
    ∀ (i : ℕ), 1 ≤ i → i ≤ 4 → |iteratedDeriv i U x|≤(B+1)*(V^(1-c))^(1+(i:ℝ)/3) := by
  intro i lo hi
  have vp:=zero_lt_one.trans_le V1
  let e:=1+(i:ℝ)/3
  have ep : 0≤e:=by dsimp only [e];positivity
  have ip : (i:ℝ)≤4:=by exact_mod_cast hi
  have ecap : e≤7/3:=by dsimp only [e];linarith only [ip]
  have tail : Real.exp (-(κ*|k*(x-ξ)|))≤V^(-(7*c/3)) := by
    rw [Real.rpow_def_of_pos vp]
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left shoulder κp.le,long]
  have normed:=abs_add_le (iteratedDeriv i U x/(k^3*k^i)-iteratedDeriv i Φ (k*(x-ξ))) (iteratedDeriv i Φ (k*(x-ξ)))
  rw [sub_add_cancel] at normed
  have b : |iteratedDeriv i U x/(k^3*k^i)|≤(B+1)*V^(-(7*c/3)):=by
    linarith only [normed,jets i lo hi,decay i lo hi,mul_le_mul_of_nonneg_left tail bp,fit]
  have den : 0<k^3*k^i:=mul_pos (pow_pos kp _) (pow_pos kp _)
  rw [abs_div,abs_of_pos den,div_le_iff₀ den] at b
  have kd : k^3*k^i=(k^3)^e := by
    dsimp only [e];rw [Real.rpow_add (pow_pos kp _),Real.rpow_one,←Real.rpow_natCast k 3,←Real.rpow_mul kp.le]
    congr 1;norm_num only [Nat.cast_ofNat];rw [show (3:ℝ)*((i:ℝ)/3)=(i:ℝ) by ring,Real.rpow_natCast]
  rw [kd] at b
  have vscale : V^(-(7*c/3))*V^e≤(V^(1-c))^e:=by
    rw [←Real.rpow_add vp,←Real.rpow_mul vp.le]
    apply Real.rpow_le_rpow_of_exponent_le V1
    nlinarith only [mul_le_mul_of_nonneg_right ecap hc]
  apply b.trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (pow_nonneg kp.le 3) kcap ep) (Real.rpow_nonneg vp.le _)).trans vscale) (by linarith only [bp])

end KS.Stability
