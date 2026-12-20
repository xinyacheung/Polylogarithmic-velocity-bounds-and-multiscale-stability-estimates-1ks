import KS.Stability.FiniteIntervals.HLReentryHalfSeries
import KS.Stability.FiniteIntervals.HLReentryProtectedJets
open Set Finset
namespace KS.Stability
/-- Fixed old protected jets, even after kᵢ drops below one, cost only one
original logarithmic spatial collar over every finite string of re-entries. -/
theorem finite_HL_reentry_collar_series {d l k B J : ℝ} (dp : 0<d) (d1 : d≤1)
    (lp : 0<l) (lq : l≤1/4) (k1 : 1≤k) (bp : 0<B) (j1 : 1≤J) (n : ℕ) :
    let kN := fun i : ℕ => d^i*k
    let BN := fun i : ℕ => (d*l)^i*B
    let A := fun i : ℕ => J*(1+(kN i)⁻¹^5)
    let G := 1+Real.log (2+2*J+B)
    (∑ i∈range n,(BN i/kN i)*(1+Real.log (2+A i+BN i)))≤
      2*(B/k)*(G+Real.log (d⁻¹^5)) := by
  intro kN BN A G
  let D := d⁻¹^5
  have kp := zero_lt_one.trans_le k1
  have jp := zero_lt_one.trans_le j1
  have D1 : 1≤D := one_le_pow₀ ((one_le_inv₀ dp).mpr d1)
  have Dp := zero_lt_one.trans_le D1
  have L1 : l≤1 := by linarith
  have g : 0≤G := by dsimp only [G]; have := Real.log_nonneg (by linarith : 1≤2+2*J+B); linarith
  have dl : 0≤Real.log D := Real.log_nonneg D1
  have rate : d*l≤1 := (mul_le_of_le_one_left lp.le d1).trans L1
  have geom (i : ℕ) : B/k * l^i = BN i / kN i := by
    dsimp only [BN,kN]; rw [mul_pow]; field_simp [dp.ne',kp.ne']
  have logrow (i : ℕ) : 1+Real.log (2+A i+BN i)≤G+(i:ℝ)*Real.log D := by
    have di : 1≤D^i := one_le_pow₀ D1
    have ki : (kN i)⁻¹^5≤D^i := by
      have pair : d^i≤kN i := le_mul_of_one_le_right (pow_nonneg dp.le _) k1
      have iv := inv_le_inv₀ (mul_pos (pow_pos dp i) kp) (pow_pos dp i)
      have bound := pow_le_pow_left₀ (inv_nonneg.mpr (mul_nonneg (pow_nonneg dp.le _) kp.le)) (iv.mpr pair) 5
      calc
        _ ≤ ((d^i)⁻¹)^5 := bound
        _ = D^i := by dsimp only [D]; rw [←inv_pow,pow_right_comm]
    have bb : BN i≤B := mul_le_of_le_one_left bp.le (pow_le_one₀ (mul_nonneg dp.le lp.le) rate)
    have bd : 2+A i+BN i≤(2+2*J+B)*D^i := by
      have posA := mul_le_mul_of_nonneg_left ki jp.le
      dsimp only [A]; nlinarith only [posA,bb,di,mul_le_mul_of_nonneg_left di jp.le,mul_le_mul_of_nonneg_left di bp.le]
    have src : 0<2+A i+BN i := by dsimp only [A,BN,kN]; positivity
    have zz := Real.log_le_log src bd
    rw [Real.log_mul (by positivity) (pow_ne_zero _ Dp.ne'),Real.log_pow] at zz
    dsimp only [G]; linarith only [zz]
  have two_geom : (∑ i∈range n,(1/2:ℝ)^i)≤2 := finite_HL_reentry_half_series n
  have term (i : ℕ) : (BN i/kN i)*(1+Real.log (2+A i+BN i))≤(1/2:ℝ)^i*((B/k)*(G+Real.log D)) := by
    rw [←geom]; have le := mul_le_mul_of_nonneg_left (logrow i) (mul_nonneg (div_nonneg bp.le kp.le) (pow_nonneg lp.le i))
    apply le.trans
    have lg := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ lp.le (show l≤1/2 by linarith) i) g
    have nat : (i:ℝ)≤(2:ℝ)^i := by exact_mod_cast (show i<2^i from Nat.lt_two_pow_self).le
    have b := mul_le_mul_of_nonneg_left nat (pow_nonneg lp.le i)
    rw [←mul_pow] at b
    have bl := b.trans (pow_le_pow_left₀ (mul_nonneg lp.le (by norm_num)) (by linarith : l*2≤1/2) i)
    have paid := mul_le_mul_of_nonneg_left (add_le_add lg (mul_le_mul_of_nonneg_right bl dl)) (div_nonneg bp.le kp.le)
    linarith only [paid]
  calc
    _ ≤ ∑ i∈range n,(1/2:ℝ)^i*((B/k)*(G+Real.log D)) := sum_le_sum (fun i _ => term i)
    _ ≤ _ := by rw [←sum_mul,mul_assoc]; exact mul_le_mul_of_nonneg_right two_geom (mul_nonneg (div_nonneg bp.le kp.le) (add_nonneg g dl))
end KS.Stability
