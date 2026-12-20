import KS.Stability.FiniteIntervals.HLProductRingCurrents
import KS.Stability.FiniteIntervals.HLJointBudget
namespace KS.Stability
/-- Fixed small-temperature price sufficient for both mean currents,
both entropy boundary currents and the curvature of the contacting cap. -/
theorem finite_HL_preselect_barrier {C δ H E : ℝ} (hC : 0<C) (hδ : 0<δ)
    (hH : 0≤H) (_hE : 0≤E) :
    ∃ Z : ℝ, 1≤Z ∧ ∀ {A D ρ temp L : ℝ}, 0<temp → temp≤1 → 1/L≤temp → 1≤L →
      0<ρ → 0<D → A≤D → 0≤A → A^2≤C*(D^2*ρ) →
      Z*temp*(1+Real.log L)≤A^2 →
      temp*C*(1+E)≤δ*A^2 ∧ |temp*(-2/ρ)|≤D^2 ∧
      4*temp*Real.log (1/temp)≤δ^2*A^2/(2*C) ∧ H*temp^2≤D^2/128 ∧
      temp*(H*temp^2)≤D/512 := by
  let Z := 1+max 0 (C*(1+E)/δ)+2*C+8*C/δ^2+128*H+(512*H)^2
  have K₀ := le_max_right 0 (C*(1+E)/δ)
  have K₁ := le_max_left 0 (C*(1+E)/δ)
  have K₂ : 0≤8*C/δ^2 := by positivity
  have large : 1≤Z := by dsimp only [Z]; nlinarith only [K₁,hC.le,K₂,hH,sq_nonneg (512*H)]
  refine ⟨Z,large,?_⟩
  intro A D ρ temp L hp hi lo hL hρ hD hAD hA lock amp
  have lp : 0<L := lt_of_lt_of_le zero_lt_one hL
  have lg : 0≤Real.log L := Real.log_nonneg hL
  have bound (z : ℝ) (hz : z≤Z) : z*temp≤A^2 := by
    have H₀ := mul_le_mul_of_nonneg_right hz hp.le
    have H₁ : 0≤Z*temp*Real.log L := mul_nonneg (mul_nonneg (by linarith) hp.le) lg
    linarith only [H₀,H₁,amp]
  have zd (z : ℝ) (hz : z≤Z) : z*temp≤D^2 := (bound z hz).trans (sq_le_sq' (by linarith) hAD)
  have small : temp^2≤temp := by nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr hi)]
  have up : Real.log (1/temp)≤Real.log L := Real.log_le_log (one_div_pos.mpr hp)
    ((div_le_iff₀ hp).mpr (by have T := (div_le_iff₀ lp).mp lo; linarith))
  have K z (h : z=C*(1+E)/δ ∨ z=2*C ∨ z=8*C/δ^2 ∨ z=128*H ∨ z=(512*H)^2) : z≤Z := by
    rcases h with h|h|h|h|h <;> subst z <;> dsimp only [Z] <;> nlinarith only [K₀,K₁,hC.le,K₂,hH,sq_nonneg (512*H)]
  refine ⟨?_,?_,?_,?_,?_⟩
  · have H₀ := bound _ (K _ (Or.inl rfl))
    have X : (C*(1+E)/δ)*temp=(temp*C*(1+E))/δ := by ring
    rw [X] at H₀
    linarith only [(div_le_iff₀ hδ).mp H₀]
  · have H₀ := bound _ (K _ (Or.inr (Or.inl rfl)))
    have V : 2*temp≤D^2*ρ := le_of_mul_le_mul_left (by nlinarith only [H₀,lock] : C*(2*temp)≤C*(D^2*ρ)) hC
    rw [abs_mul,abs_of_pos hp,abs_div,abs_of_pos hρ]
    norm_num
    calc _ = (2*temp)/ρ := by ring
         _ ≤ _ := (div_le_iff₀ hρ).mpr V
  · apply (le_div_iff₀ (by positivity)).mpr
    have X := mul_le_mul_of_nonneg_left up (show 0≤4*temp*(2*C) by positivity)
    have Y := mul_le_mul_of_nonneg_right (K _ (Or.inr (Or.inr (Or.inl rfl)))) (show 0≤temp*Real.log L by positivity)
    have Y₁ : (8*C/δ^2)*(temp*Real.log L)≤A^2 := by nlinarith only [Y,amp,mul_nonneg (show 0≤Z by linarith) hp.le]
    have Y₂ := (div_le_iff₀ (sq_pos_of_pos hδ)).mp (show (8*C*(temp*Real.log L))/δ^2≤A^2 by linarith only [show (8*C*(temp*Real.log L))/δ^2=(8*C/δ^2)*(temp*Real.log L) by ring,Y₁])
    nlinarith only [X,Y₂]
  · have X := zd _ (K _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    nlinarith only [X,mul_le_mul_of_nonneg_left small hH]
  · have X := zd _ (K _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    have Y : (512*H*temp)^2≤D^2 := by nlinarith only [X,mul_le_mul_of_nonneg_left small (sq_nonneg (512*H))]
    have P := (sq_le_sq.mp Y)
    rw [abs_of_nonneg (by positivity),abs_of_pos hD] at P
    have T : temp*(H*temp^2)≤H*temp := by nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left small hp.le) hH,mul_le_mul_of_nonneg_left small hH]
    linarith
end KS.Stability
