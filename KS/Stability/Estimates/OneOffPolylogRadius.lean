import KS.Stability.Estimates.StoppedBackgroundRate
open Set MeasureTheory
namespace KS.Stability
/-- Entrance and final fragment costs only require a fixed polylogarithmic
root amplitude. In particular the previously obtained exponent 3/2 is enough
for this single payment, independently of any sharper amplitude bootstrap. -/
theorem one_off_polylog_amplitude (A α p : ℝ) (hA : 0≤A) (hp : 0≤p) :
    ∃ J : ℝ,0≤J ∧ ∀ t M : ℝ,0≤t → 0≤M →
      M≤A*(1+Real.log (2+t))^α → M^p≤J*(1+t) := by
  obtain ⟨n,hn⟩ := exists_nat_ge (α*p)
  obtain ⟨K,hK,HK⟩ := one_off_log_amplitude 1 zero_le_one n
  refine ⟨A^p*K,mul_nonneg (Real.rpow_nonneg hA _) hK,?_⟩
  intro t M ht hM bound
  let x := 1+Real.log (2+t)
  have hx : 1≤x := by dsimp [x]; linarith only [Real.log_nonneg (by linarith : 1≤2+t)]
  have h := HK t x ht (zero_le_one.trans hx) (by simp [x])
  have hy : x^(α*p)≤x^n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx hn
  calc
    M^p ≤ (A*x^α)^p := Real.rpow_le_rpow hM bound hp
    _ = A^p*x^(α*p) := by rw [Real.mul_rpow hA (by positivity),← Real.rpow_mul (zero_le_one.trans hx)]
    _ ≤ A^p*(K*(1+t)) := mul_le_mul_of_nonneg_left (hy.trans h) (Real.rpow_nonneg hA _)
    _ = _ := by ring
end KS.Stability