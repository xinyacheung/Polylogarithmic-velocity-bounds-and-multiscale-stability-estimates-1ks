import KS.Stability.Ritz.ModeLedger
import KS.Stability.Ritz.ModeLedgerSound

open Complex
namespace KS.Stability.RitzModeLedger
open RitzReadoutData

private theorem sum_bound (xs : List Entry) (u : Entry → ℤ) (v : Entry → ℝ)
    (j : Fin 4) (h : ∀ a ∈ xs, |(u a:ℝ)/shotScale - v a| ≤ (charge a j:ℝ)/shotScale) :
    |((xs.map u).sum:ℝ)/shotScale - (xs.map v).sum| ≤ (bill xs j:ℝ)/shotScale := by
  induction xs with
  | nil => simp [bill]
  | cons a xs ih =>
    have H := h a (by simp)
    have T := ih (fun b hb => h b (by simp [hb]))
    simp only [bill,List.map_cons,List.sum_cons,Int.cast_add,add_div] at T ⊢
    rw [add_sub_add_comm]
    exact (abs_add_le ..).trans (add_le_add H T)

private theorem filtered_sum (xs : List Entry) (u : RitzReadoutMode → ℤ) :
    (((xs.filter keep).map toMode).map u).sum =
      (xs.map fun a => if keep a then u (toMode a) else 0).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : keep a <;> simp [h,List.map_map] at * <;> assumption

/-- Every term is indexed by the original row and slot. The retained summand uses
the original rounded readout, while the discarded summand keeps its true value. -/
theorem sampled_full_error (i : Fin 4096) (r : ℕ → ℕ → ℂ) (c : ℕ → ℕ → Fin 4 → ℂ)
    (hr : ∀ a ∈ entries, ‖r a.n a.k‖ ≤ 1)
    (ho : ∀ a ∈ entries, a.osc.Holds (r a.n a.k))
    (hc : ∀ a ∈ entries, ∀ j, (channel a j).Holds (c a.n a.k j)) :
    ∃ b, RitzReadoutMode.price i.val sqrt b (RitzSector0.sample i.val)
      (RitzSector1.sample i.val) = true ∧ ∀ j,
      |(RitzReadoutMode.channel b j:ℝ)/shotScale -
        (entries.map (fun a => (c a.n a.k j * (r a.n a.k)^i.val).re)).sum| ≤
        (cap j:ℝ)/10^10 := by
  obtain ⟨b,ok,channels⟩ := RitzReadoutMode.sampled_channels i
  refine ⟨b,ok,?_⟩
  intro j
  let u := fun m : RitzReadoutMode => RitzReadoutMode.rounded
    (RitzReadoutMode.coefficient m j) ((m.next^[i.val]) unitPhase)
  have heq : RitzReadoutMode.channel b j =
      (entries.map fun a => if keep a then u (toMode a) else 0).sum := by
    rw [←filtered_sum entries u,filtered]
    exact channels j
  rw [heq]
  refine (sum_bound entries _ _ j ?_).trans (normalized_bill j)
  intro a ha
  cases h : keep a with
  | true =>
    have hm : toMode a ∈ modes := by
      rw [←filtered]
      exact List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨ha,h⟩,rfl⟩
    have H := RitzReadoutMode.retained_term_error (toMode a) hm j (c := c a.n a.k j) (e := (radius (channel a j):ℝ)/shotScale)
      (hr a ha) (center_error (ho a ha))
      (by rw [coefficient_eq]; exact center_error (hc a ha j)) i
    simpa [h,u] using H.trans (retained_charge a j i h (ho a ha) (hc a ha j))
  | false =>
    have hz := ShotIntBox.norm_bounds (hc a ha j)
    have hp : (0:ℝ) < shotScale := by exact_mod_cast shot_scale_pos
    have H : ‖c a.n a.k j‖ ≤ (upper (channel a j):ℝ)/shotScale :=
      (le_div_iff₀ hp).mpr (by simpa [upper,ShotIntBox.upper,mul_comm] using hz.2)
    have hh : ‖r a.n a.k‖ ^ i.val ≤ 1 := pow_le_one₀ (norm_nonneg _) (hr a ha)
    have B : |(c a.n a.k j * r a.n a.k ^ i.val).re| ≤ (upper (channel a j):ℝ)/shotScale := (abs_re_le_norm (c a.n a.k j * r a.n a.k ^ i.val)).trans
      (by rw [norm_mul,norm_pow]; exact (mul_le_of_le_one_right (norm_nonneg _) hh).trans H)
    simpa only [h,charge,Bool.false_eq_true,ite_false,Int.cast_zero,zero_div,zero_sub,abs_neg] using B

end KS.Stability.RitzModeLedger
