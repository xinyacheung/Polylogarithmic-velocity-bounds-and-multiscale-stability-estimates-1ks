import KS.Stability.FiniteIntervals.HLReentryNaturalPrices
import KS.Stability.FiniteIntervals.HLReentryCollarSeries
import KS.Stability.FiniteIntervals.HLReentryCollarPower
open Finset
namespace KS.Stability
/-- Uniform physical erosion and antidiffusion budgets for the whole true
iteration including every varying derivative cap and its logarithm. -/
theorem finite_HL_reentry_physical_budgets {r d l K L C J : ℝ} (rp : 0<r)
    (dp : 0<d) (dsmall : d≤1/2) (lp : 0<l) (lpaid : l≤d^5) (lq : l≤1/4)
    (K1 : 1≤K) (L1 : 1≤L) (C1 : 1≤C) (J1 : 1≤J) :
    let k := K*L^(1/6:ℝ)
    let B := k*L/2
    let kN := fun i : ℕ => d^i*k
    let BN := fun i : ℕ => (d*l)^i*B
    let rN := fun i : ℕ => r/(kN i)
    let A := fun i : ℕ => J*(1+(kN i)⁻¹^5)
    let T := fun i : ℕ => (BN i)^(3/2:ℝ)
    let W := fun i : ℕ => C*BN i*(1+Real.log (2+A i+BN i))
    let P := 21+Real.log (2+2*J+K)+Real.log (d⁻¹^5)
    (∀ n : ℕ,(∑ i∈range n,(rN i)^4*T i)≤2*r^4*L^(13/12:ℝ)) ∧
      (∀ n : ℕ,(∑ i∈range n,rN i*W i)≤r*C*P*L^(11/10:ℝ)) ∧
      ∀ i : ℕ,(rN i)^2*(BN i)^(3/4:ℝ)≤r^2*L^(13/24:ℝ) := by
  intro k B kN BN rN A T W P
  have Kp := zero_lt_one.trans_le K1
  have Lp := zero_lt_one.trans_le L1
  have k1 : 1≤k := one_le_mul_of_one_le_of_one_le K1 (Real.one_le_rpow L1 (by norm_num))
  have kp := zero_lt_one.trans_le k1
  have bp : 0<B := by dsimp only [B]; positivity
  have knp (i : ℕ) : 0<kN i := mul_pos (pow_pos dp _) kp
  have d1 : d≤1 := by linarith
  obtain ⟨_,_,age,fee⟩ := finite_HL_first_sixth_scales L1 K1
  obtain ⟨fs,ts⟩ := finite_HL_reentry_natural_prices dp dsmall lp lpaid kp bp
  have ri (i m : ℕ) : (rN i)^m=r^m*(kN i)^(-(m:ℝ)) := by
    dsimp only [rN]; rw [div_pow,Real.rpow_neg (knp i).le,Real.rpow_natCast]; ring
  refine ⟨?_,?_,?_⟩
  · intro n
    have sc := (ts n).trans (mul_le_mul_of_nonneg_left age (by norm_num : (0:ℝ)≤2))
    have full := mul_le_mul_of_nonneg_left sc (pow_nonneg rp.le 4)
    have eq (i : ℕ) : (rN i)^4*T i=r^4*((kN i)^(-4:ℝ)*(BN i)^(3/2:ℝ)) := by rw [ri]; dsimp only [T]; norm_num; ring
    simp_rw [eq]; rw [←mul_sum]; nlinarith only [full]
  · intro n
    have S := finite_HL_reentry_collar_series dp d1 lp lq k1 bp J1 n
    have pay := finite_HL_reentry_collar_power L1 K1 J1 dp d1
    have comp := S.trans pay
    have full := mul_le_mul_of_nonneg_left comp (mul_nonneg rp.le (zero_le_one.trans C1))
    have eq (i : ℕ) : rN i*W i=(r*C)*((BN i/kN i)*(1+Real.log (2+A i+BN i))) := by dsimp only [rN,W]; ring
    simp_rw [eq]; rw [←mul_sum]; nlinarith only [full]
  · intro i
    have frac : (1/2:ℝ)^i≤1 := pow_le_one₀ (by norm_num) (by norm_num)
    have ub := (fs i).trans (mul_le_of_le_one_left (mul_nonneg (Real.rpow_nonneg kp.le _) (Real.rpow_nonneg bp.le _)) frac)
    have all := mul_le_mul_of_nonneg_left (ub.trans fee) (sq_nonneg r)
    rw [ri,mul_assoc]; change r^2*((kN i)^(-2:ℝ)*(BN i)^(3/4:ℝ))≤r^2*L^(13/24:ℝ)
    exact all
end KS.Stability
