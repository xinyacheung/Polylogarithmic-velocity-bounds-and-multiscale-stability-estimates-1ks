import KS.Stability.FiniteIntervals.ProtectedHLMinimum
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability
/-- The central finite foot gives a competitor for both neighbors on the same birth interval. -/
theorem finite_HL_common_birth (H : ℝ → ℝ) (hH : Continuous H)
    {l u τ : ℝ} (hI : l≤u) (hτ : 0<τ) (x r : ℝ) :
    let Q := finiteProtectedHLValue H l u τ
    Q (x+r)+Q (x-r)-2*Q x≤r^2/τ := by
  intro Q
  have C (z : ℝ) : Continuous (shallowForesightAction H τ z) :=
    hH.add (((continuous_const.sub continuous_id).pow 2).div_const _)
  have ex (z : ℝ) := isCompact_Icc.exists_isMinOn ⟨l,le_rfl,hI⟩ (C z).continuousOn
  obtain ⟨y,hy,hm⟩ := ex x
  have mid := finiteProtectedHLValue_eq_of_min hy (fun z hz => hm hz)
  have candidate (z : ℝ) : Q z≤shallowForesightAction H τ z y := by
    obtain ⟨w,hw,hmin⟩ := ex z
    exact (finiteProtectedHLValue_eq_of_min hw (fun w' h => hmin h)).trans_le (hmin hy)
  have P := add_le_add (candidate (x+r)) (candidate (x-r))
  change Q x=shallowForesightAction H τ x y at mid
  rw [mid]
  apply (sub_le_sub_right P _).trans
  unfold shallowForesightAction
  apply le_of_eq
  field_simp [hτ.ne']; ring
theorem finite_HL_common_birth_slope {H F : ℝ → ℝ} (hH : Continuous H)
    {l u τ x r E₁ E₂ : ℝ} (hI : l≤u) (hτ : 0<τ) (hr : 0<r)
    (lower : finiteProtectedHLValue H l u τ x-F x≤E₁)
    (right : F (x+r)-finiteProtectedHLValue H l u τ (x+r)≤E₂)
    (left : F (x-r)-finiteProtectedHLValue H l u τ (x-r)≤E₂) :
    (F (x+r)-F x)/r-(F x-F (x-r))/r ≤ r/τ+2*(E₁+E₂)/r := by
  have B := finite_HL_common_birth H hH hI hτ x r
  change finiteProtectedHLValue H l u τ (x+r)+finiteProtectedHLValue H l u τ (x-r)-
    2*finiteProtectedHLValue H l u τ x≤r^2/τ at B
  rw [←sub_div]
  apply (div_le_iff₀ hr).mpr
  rw [add_mul,div_mul_cancel₀ _ hr.ne']
  have same : r/τ*r=r^2/τ := by ring
  rw [same]
  linarith only [B,lower,left,right]
end KS.Stability