import KS.Stability.FiniteIntervals.HLReentryHalfSeries
import KS.Stability.FiniteIntervals.HLFirstUnitScales
open Finset
namespace KS.Stability
/-- Uniform summable physical history and monotone antidiffusion throughout
arbitrarily many genuine re-entry steps, including the late steps kᵢ<1. -/
theorem finite_HL_reentry_natural_prices {d l k B : ℝ} (dp : 0<d) (dsmall : d≤1/2)
    (lp : 0<l) (lpaid : l≤d^5) (kp : 0<k) (bp : 0<B) :
    let kN := fun i : ℕ => d^i*k
    let BN := fun i : ℕ => (d*l)^i*B
    (∀ i : ℕ,(kN i)^(-2:ℝ)*(BN i)^(3/4:ℝ)≤(1/2:ℝ)^i*(k^(-2:ℝ)*B^(3/4:ℝ))) ∧
      ∀ n : ℕ, (∑ i∈range n,(kN i)^(-4:ℝ)*(BN i)^(3/2:ℝ))≤2*(k^(-4:ℝ)*B^(3/2:ℝ)) := by
  intro kN BN
  let θ := d^(-2:ℝ)*(d*l)^(3/4:ℝ)
  have d1 : d≤1 := by linarith
  have θp : 0≤θ := mul_nonneg (Real.rpow_nonneg dp.le _) (Real.rpow_nonneg (mul_nonneg dp.le lp.le) _)
  have max' : d*l≤d^(6:ℝ) := by
    have := mul_le_mul_of_nonneg_left lpaid dp.le
    norm_num; nlinarith only [this]
  have tmp := Real.rpow_le_rpow (mul_nonneg dp.le lp.le) max' (by norm_num : (0:ℝ)≤3/4)
  have fee := mul_le_mul_of_nonneg_left tmp (Real.rpow_nonneg dp.le (-2))
  change θ≤d^(-2:ℝ)*(d^(6:ℝ))^(3/4:ℝ) at fee
  rw [←Real.rpow_mul dp.le,←Real.rpow_add dp] at fee
  have θhalf : θ≤1/2 := fee.trans ((Real.rpow_le_rpow_of_exponent_ge dp d1 (by norm_num : (1:ℝ)≤ -2+6*(3/4))).trans ((Real.rpow_one d).le.trans dsmall))
  have powid (i : ℕ) (x : ℝ) (xp : 0<x) (e : ℝ) : (x^i)^e=(x^e)^i := by
    rw [←Real.rpow_natCast x i,←Real.rpow_natCast (x^e) i,←Real.rpow_mul xp.le,←Real.rpow_mul xp.le,mul_comm (i:ℝ)]
  have split (i : ℕ) (e f : ℝ) :
      (kN i)^e*(BN i)^f=(d^e*(d*l)^f)^i*(k^e*B^f) := by
    dsimp only [kN,BN]
    rw [Real.mul_rpow (pow_nonneg dp.le _) kp.le,Real.mul_rpow (pow_nonneg (mul_nonneg dp.le lp.le) _) bp.le,powid i d dp,powid i (d*l) (mul_pos dp lp),mul_pow]; ring
  have both : d^(-4:ℝ)*(d*l)^(3/2:ℝ)=θ^2 := by
    dsimp only [θ]; rw [mul_pow,←Real.rpow_natCast (d^(-2:ℝ)) 2,←Real.rpow_natCast ((d*l)^(3/4:ℝ)) 2,←Real.rpow_mul dp.le,←Real.rpow_mul (mul_nonneg dp.le lp.le)]
    norm_num
  have half2 : θ^2≤1/2 := by nlinarith only [mul_le_mul θhalf θhalf θp (by norm_num : (0:ℝ)≤1/2)]
  constructor
  · intro i; rw [split]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ θp θhalf _) (by positivity)
  · intro n
    have geom : (∑ i∈range n,(1/2:ℝ)^i)≤2 := finite_HL_reentry_half_series n
    calc
      _ ≤ ∑ i∈range n,(1/2:ℝ)^i*(k^(-4:ℝ)*B^(3/2:ℝ)) := by
        apply sum_le_sum; intro i _; rw [split,both]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg θ) half2 _) (by positivity)
      _ ≤ _ := by rw [←sum_mul]; exact mul_le_mul_of_nonneg_right geom (by positivity)
end KS.Stability
