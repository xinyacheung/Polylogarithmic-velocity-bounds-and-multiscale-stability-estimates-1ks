import KS.Stability.FiniteIntervals.HLFirstParameterPrices
namespace KS.Stability
/-- Fixed first-ball radius and amplitude. Paying the source proof's coarser
1/20 exponent keeps both old history and antidiffusion inside its reserves.
The actual inscribed ball has half the displayed upper radius kL. -/
theorem finite_HL_first_unit_scales {L K : ℝ} (hL : 1≤L) (hK : 1≤K) :
    let k := K*L^(19/100:ℝ)
    let B := k*L/2
    0<k ∧ K*L^(19/25:ℝ)≤k^5 ∧
      k^(-4:ℝ)*B^(3/2:ℝ)≤L^(41/40:ℝ) ∧ k^(-2:ℝ)*B^(3/4:ℝ)≤L^(41/80:ℝ) := by
  intro k B
  have lp := zero_lt_one.trans_le hL
  have kp := zero_lt_one.trans_le hK
  have lp' := Real.rpow_pos_of_pos lp (19/100:ℝ)
  have kpos : 0<k := mul_pos kp lp'
  have k0 : L^(19/100:ℝ)≤k := le_mul_of_one_le_left lp'.le hK
  have bpos : 0<B := by dsimp [B]; positivity
  have bmax : B≤k*L := by dsimp [B]; linarith only [mul_nonneg kpos.le lp.le]
  have changeK (a b : ℝ) (nonneg : 0≤b) (ab : a+b≤0) :
      k^a*B^b≤L^((19/100)*(a+b)+b) := by
    have step := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow bpos.le bmax nonneg) (Real.rpow_nonneg kpos.le a)
    rw [Real.mul_rpow kpos.le lp.le,←mul_assoc,←Real.rpow_add kpos] at step
    have price := Real.rpow_le_rpow_of_nonpos lp' k0 ab
    rw [←Real.rpow_mul lp.le] at price
    exact step.trans ((mul_le_mul_of_nonneg_right price (Real.rpow_nonneg lp.le b)).trans_eq (Real.rpow_add lp _ _).symm)
  refine ⟨kpos,?_,?_,?_⟩
  · have K5 : K≤K^5 := by nlinarith only [pow_le_pow_right₀ hK (show 1≤5 by decide)]
    have id : k^5=K^5*L^(19/20:ℝ) := by
      dsimp [k]; rw [mul_pow,←Real.rpow_natCast (L^(19/100:ℝ)) 5,←Real.rpow_mul lp.le]; norm_num
    rw [id]
    exact mul_le_mul K5 (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (Real.rpow_nonneg lp.le _) (pow_nonneg kp.le 5)
  · simpa only [show (19/100:ℝ)*(-4+3/2)+3/2=41/40 by norm_num] using changeK (-4) (3/2) (by norm_num) (by norm_num)
  · simpa only [show (19/100:ℝ)*(-2+3/4)+3/4=41/80 by norm_num] using changeK (-2) (3/4) (by norm_num) (by norm_num)
end KS.Stability