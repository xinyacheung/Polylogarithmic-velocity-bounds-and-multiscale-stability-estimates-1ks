import KS.Stability.FiniteIntervals.HLReentryNaturalPrices
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Filter Real Finset
open scoped Topology
namespace KS.Stability
/-- The entire backward physical history fits in half a unit of time.
The small antidiffusion condition is uniform over all earlier levels. -/
theorem polylog_reentry_history {d l η : ℝ} (dp : 0<d) (dsmall : d≤1/2)
    (lp : 0<l) (lpaid : l≤d^5) (ep : 0<η) :
    ∀ᶠ B : ℝ in atTop, ∀ r : ℝ,0<r →
    let ri := fun i : ℕ => r/(d^i*(r*B))
    let bi := fun i : ℕ => (d*l)^i*B
    (∀ i : ℕ,(ri i)^2*(bi i)^(3/4:ℝ)≤η) ∧
    ∀ n : ℕ,(∑ i∈range n,(ri i)^4*(bi i)^(3/2:ℝ))≤1/2 := by
  have H := tendsto_rpow_neg_atTop (show (0:ℝ)<5/4 by norm_num)
  have G := tendsto_rpow_neg_atTop (show (0:ℝ)<5/2 by norm_num)
  filter_upwards [eventually_gt_atTop (0:ℝ),H.eventually_lt_const ep,G.eventually_lt_const (show (0:ℝ)<1/4 by norm_num)] with B bp anti time
  intro r rp ri bi
  let k := fun i : ℕ => d^i*B
  have kp (i : ℕ) : 0<k i := mul_pos (pow_pos dp i) bp
  have cancel (i : ℕ) : ri i=(k i)⁻¹ := by dsimp only [ri,k]; field_simp
  have two (i : ℕ) : (ri i)^2=(k i)^(-2:ℝ) := by
    rw [cancel,inv_pow,Real.rpow_neg (kp i).le];norm_num
  have four (i : ℕ) : (ri i)^4=(k i)^(-4:ℝ) := by
    rw [cancel,inv_pow,Real.rpow_neg (kp i).le];norm_num
  obtain ⟨step,sum⟩ := finite_HL_reentry_natural_prices dp dsmall lp lpaid bp bp
  have e : B^(-2:ℝ)*B^(3/4:ℝ)=B^(-(5/4:ℝ)) := by rw [←Real.rpow_add bp];norm_num
  have t : B^(-4:ℝ)*B^(3/2:ℝ)=B^(-(5/2:ℝ)) := by rw [←Real.rpow_add bp];norm_num
  constructor
  · intro i
    rw [two]
    have h := step i
    rw [e] at h
    exact h.trans ((mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num : (1/2:ℝ)≤1)) (Real.rpow_nonneg bp.le _)).trans (by simpa using anti.le))
  · intro n
    simp_rw [four]
    have h := sum n
    rw [t] at h
    exact h.trans (by linarith only [time])
end KS.Stability