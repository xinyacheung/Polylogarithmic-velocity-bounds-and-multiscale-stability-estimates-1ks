import KS.Stability.Estimates.WindowDissipativeGronwall
import KS.Stability.Estimates.StrongWeakPairing
open Set Filter MeasureTheory intervalIntegral
open scoped Topology InnerProduct
namespace KS.Stability
/-- The forward energy solution only has a weak trace at the last time.
A single fixed terminal test suffices to retain the curvature cost there. -/
theorem weak_terminal_dissipation (u : ℝ → CellL2) (D : ℝ → ℝ)
    (T L : ℝ) (hT : 0≤T) (hL : 0≤L)
    (hw : ∀ z,Continuous (fun r => inner ℝ (u r) z))
    (hE : IntervalIntegrable (fun r => ‖u r‖^2) volume 0 T)
    (hD : IntervalIntegrable D volume 0 T) (hD0 : ∀ t,0≤D t)
    (H : ∀ t,0≤t → t<T → ‖u t‖^2-‖u 0‖^2+(∫ r in 0..t,D r)≤L*(∫ r in 0..t,‖u r‖^2)) :
    ∀ b ∈ Icc 0 T,‖u b‖^2+(∫ r in 0..b,D r)≤‖u 0‖^2*Real.exp (L*b) := by
  intro b hb
  have K := window_dissipative_gronwall (fun r => ‖u r‖^2) D T L hT hL hE hD hD0 H
  rcases hb.2.lt_or_eq with h|heqT
  · exact K b hb.1 h
  subst b
  rcases hT.eq_or_lt with he|hpos
  · subst T; simp
  have : NeBot (𝓝[Ico 0 T] T) := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_Ico hpos.ne]; exact ⟨hT,le_rfl⟩)
  let A := fun r => 2*inner ℝ (u r) (u T)-‖u T‖^2
  have hA : Continuous A := (continuous_const.mul (hw _)).sub continuous_const
  have hB : Continuous (fun r : ℝ => ‖u 0‖^2*Real.exp (L*r)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hi := continuousOn_primitive_interval' hD left_mem_uIcc
  rw [uIcc_of_le hT] at hi
  have hd := (hi T ⟨hT,le_rfl⟩).mono (show Ico 0 T ⊆ Icc 0 T from Ico_subset_Icc_self)
  have heq : A T=‖u T‖^2 := by dsimp [A]; rw [real_inner_self_eq_norm_sq]; ring
  rw [← heq]
  apply le_of_tendsto_of_tendsto ((hA.continuousWithinAt).add hd) hB.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin (a := T) (s := Ico 0 T)] with r hr
  have hx := sq_nonneg ‖u r-u T‖
  rw [norm_sub_sq_real] at hx
  have ha : A r≤‖u r‖^2 := by dsimp [A]; linarith
  exact (add_le_add ha le_rfl).trans (K r hr.1 hr.2)
end KS.Stability
