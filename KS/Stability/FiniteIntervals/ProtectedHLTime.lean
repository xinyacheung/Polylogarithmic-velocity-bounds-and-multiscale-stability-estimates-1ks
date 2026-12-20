import KS.Stability.FiniteIntervals.ProtectedHLAge
import KS.Stability.FiniteIntervals.ProtectedHLPhysical

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology

namespace KS.Stability

theorem finiteProtectedHLValue_age_lipschitz {H : ℝ → ℝ}
    {a b σ τ x M : ℝ} (hσ : 0<σ) (hτ : 0<τ) (hM : 0≤M)
    (hx : x∈Icc a b)
    (hH : ∀ y∈Icc a b,∀ z∈Icc a b,|H y-H z|≤M*|y-z|) :
    |finiteProtectedHLValue H a b τ x-finiteProtectedHLValue H a b σ x|
      ≤(M^2/2)*|τ-σ| := by
  rcases le_total σ τ with h|h
  · obtain ⟨h₀,hb⟩ := finiteProtectedHLValue_age_difference hσ h hM hx hH
    rw [abs_sub_comm (finiteProtectedHLValue H a b τ x),abs_of_nonneg h₀,
      abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith only [hb]
  · obtain ⟨h₀,hb⟩ := finiteProtectedHLValue_age_difference hτ h hM hx hH
    rw [abs_of_nonneg h₀,abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith only [hb]

/-- Nonexpansiveness is on the same actual finite birth interval. -/
theorem finiteProtectedHLValue_height_nonexpansive {H G : ℝ → ℝ}
    {a b τ x M δ : ℝ} (hτ : 0<τ) (hM : 0≤M) (hx : x∈Icc a b)
    (hH : ∀ y∈Icc a b,∀ z∈Icc a b,|H y-H z|≤M*|y-z|)
    (hG : ∀ y∈Icc a b,∀ z∈Icc a b,|G y-G z|≤M*|y-z|)
    (hδ : ∀ y∈Icc a b,|H y-G y|≤δ) :
    |finiteProtectedHLValue H a b τ x-finiteProtectedHLValue G a b τ x|≤δ := by
  obtain ⟨y,hy,hmH,heH,_⟩ := finiteProtectedHLValue_attained hτ hM hx hH
  obtain ⟨z,hz,hmG,heG,_⟩ := finiteProtectedHLValue_attained hτ hM hx hG
  have hup := heH.trans_le (hmH z hz)
  have hlo := heG.trans_le (hmG y hy)
  have h₁ := (le_abs_self (H z-G z)).trans (hδ z hz)
  have h₂ := (neg_le_abs (H y-G y)).trans (hδ y hy)
  rw [heH] at hup
  rw [heG] at hlo
  rw [heH,heG]
  dsimp only [shallowForesightAction] at hup hlo ⊢
  exact abs_le.mpr ⟨by linarith only [hlo,h₂],by linarith only [hup,h₁]⟩

/-- A direct time modulus avoids differentiating any selected minimizing
foot. Its coarse K+M²/2 is for endpoint protection, not the HJ defect D. -/
theorem finiteProtectedHLDeficit_time_bound {H : ℝ → ℝ → ℝ}
    {a b t₀ t₁ x M K : ℝ} (hM : 0≤M) (hx : x∈Icc a b)
    (hS : ∀ t∈Ico t₀ t₁,∀ y∈Icc a b,∀ z∈Icc a b,|H t y-H t z|≤M*|y-z|)
    (hT : ∀ t∈Ico t₀ t₁,∀ s∈Ico t₀ t₁,∀ y∈Icc a b,|H t y-H s y|≤K*|t-s|)
    {t s : ℝ} (ht : t∈Ico t₀ t₁) (hs : s∈Ico t₀ t₁) :
    |finiteProtectedHLDeficit H a b t₀ t₁ x t-
      finiteProtectedHLDeficit H a b t₀ t₁ x s|≤(K+M^2/2)*|t-s| := by
  have hvar := finiteProtectedHLValue_height_nonexpansive (sub_pos.mpr ht.2) hM hx
    (hS t ht) (hS s hs) (fun y hy => hT t ht s hs y hy)
  have hage := finiteProtectedHLValue_age_lipschitz (sub_pos.mpr hs.2)
    (sub_pos.mpr ht.2) hM hx (hS s hs)
  calc
    _ = |finiteProtectedHLValue (H t) a b (t₁-t) x-
        finiteProtectedHLValue (H s) a b (t₁-s) x| := by
      unfold finiteProtectedHLDeficit
      congr 1
      ring
    _ ≤ |finiteProtectedHLValue (H t) a b (t₁-t) x-
        finiteProtectedHLValue (H s) a b (t₁-t) x|+
        |finiteProtectedHLValue (H s) a b (t₁-t) x-
        finiteProtectedHLValue (H s) a b (t₁-s) x| := abs_sub_le _ _ _
    _ ≤ K*|t-s|+(M^2/2)*|(t₁-t)-(t₁-s)| := add_le_add hvar hage
    _ = _ := by
      rw [show (t₁-t)-(t₁-s)=s-t by ring,abs_sub_comm s t]
      ring


end KS.Stability
