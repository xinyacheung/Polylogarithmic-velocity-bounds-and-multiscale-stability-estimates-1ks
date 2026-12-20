import KS.Stability.FiniteIntervals.HLTrueUpper
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- For the upper side alone the single radius 1/√L pays both physical
operators on the same true finite rectangle, for every L≥1 and |r|≤1. -/
theorem finite_HL_true_upper_rate (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p s x₀ r L a l h x M : ℝ) (hL : 1≤L) (hr : |r|≤1) (ha : a<0) (hs : 0<s+r^4*(L*a))
    (hM : 0≤M) (hx : x∈Ioo (l+4*M+1) (h-4*M-1))
    (cap : ∀ t∈Icc (0:ℝ) 2,∀ w∈Icc l h, |finiteProtectedHLSlowVelocity φ hφ p s x₀ r L t w|≤M) :
    let H := finiteProtectedHLSlowHeight φ hφ p s x₀ r L
    H 2 x-finiteProtectedHLValue (H 0) l h 2 x ≤
      2*M*(1+rayKernelCost 3+rayKernelCost 1)/(Real.sqrt L) := by
  intro H
  let b := Real.sqrt L
  have b1 : 1≤b := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hL
  have bp : 0<b := zero_lt_one.trans_le b1
  have b2 : b^2=L := Real.sq_sqrt (zero_le_one.trans hL)
  have bd : b⁻¹≤1 := (inv_le_one₀ bp).mpr b1
  have P := finite_HL_true_upper φ hφ p s x₀ r L a l h x b⁻¹ M (zero_lt_one.trans_le hL)
    ha hs (inv_pos.mpr bp) hM ⟨by linarith only [hx.1,bd],by linarith only [hx.2,bd]⟩ cap
  have mass (j : ℕ) : 0≤rayKernelCost j :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => abs_nonneg _)
  have pref₃ : (L^3)⁻¹*(M*rayKernelCost 3/(b⁻¹)^3)=M*rayKernelCost 3/b^3 := by
    rw [←b2]; field_simp [bp.ne']
  have pref₁ : (r^2/L)*(M*rayKernelCost 1/b⁻¹)=r^2*(M*rayKernelCost 1)/b := by
    rw [←b2]; field_simp [bp.ne']
  have low : b≤b^3 := by nlinarith only [mul_nonneg (sub_nonneg.mpr b1) (mul_nonneg bp.le (show 0≤b+1 by linarith))]
  have J := div_le_div_of_nonneg_left (mul_nonneg hM (mass 3)) bp low
  have K : r^2*(M*rayKernelCost 1)/b≤(M*rayKernelCost 1)/b := by
    apply div_le_div_of_nonneg_right _ bp.le
    apply mul_le_of_le_one_left (mul_nonneg hM (mass 1))
    nlinarith only [mul_self_le_mul_self (abs_nonneg r) hr,sq_abs r]
  rw [pref₃,pref₁] at P
  change _≤2*M*(1+rayKernelCost 3+rayKernelCost 1)/b
  try dsimp only at P
  simp only [div_eq_mul_inv] at J K P ⊢
  linarith only [J,K,P]
end KS.Stability