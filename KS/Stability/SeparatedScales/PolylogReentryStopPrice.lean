import KS.Stability.FiniteIntervals.HLReentryNaturalPrices
namespace KS.Stability
/-- Uniform terminal scale for any finite stopping index. -/
theorem polylog_reentry_stop_price {d c B F r : ℝ} (dp : 0<d) (cp : 0<c)
    (bp : 0<B) (rp : 0<r) (small : d≤c^100) (n : ℕ)
    (stop : (d*(c*d^5))^n*B≤F) :
    (d^n*(r*B))^601≤F^100*r^601*B^501 := by
  let l := c*d^5
  have one : d^601≤(d*l)^100 := by
    calc d^601 = d*d^600 := by ring
         _ ≤ c^100*d^600 := mul_le_mul_of_nonneg_right small (pow_nonneg dp.le _)
         _ = (d*l)^100 := by dsimp [l]; ring
  have lift : (d^n)^601≤((d*l)^n)^100 := by
    simpa only [←pow_mul,Nat.mul_comm n] using pow_le_pow_left₀ (pow_nonneg dp.le _) one n
  have t := pow_le_pow_left₀ (show 0≤(d*l)^n*B by dsimp [l]; positivity) stop 100
  calc (d^n*(r*B))^601 = (d^n)^601*(B^100*r^601*B^501) := by ring
       _ ≤ ((d*l)^n)^100*(B^100*r^601*B^501) := mul_le_mul_of_nonneg_right lift (by positivity)
       _ = ((d*l)^n*B)^100*(r^601*B^501) := by ring
       _ ≤ F^100*(r^601*B^501) := mul_le_mul_of_nonneg_right t (by positivity)
       _ = _ := by ring
end KS.Stability