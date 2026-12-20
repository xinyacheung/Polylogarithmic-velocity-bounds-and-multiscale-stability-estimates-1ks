import KS.Stability.Ritz.ReadoutChannels

namespace KS.Stability.RitzReadoutMode
open RitzReadoutData

theorem rounded_real_error (c p : RitzPhase) :
    |(rounded c p:ℝ)/shotScale-(c.val*p.val).re| ≤ 1/(shotScale:ℝ) := by
  have h := RitzPhase.component_error (c.x*p.x-c.y*p.y)
  push_cast at h
  change |((↑((c.x*p.x-c.y*p.y)/shotScale):ℝ)/shotScale) -
    ((c.x/(shotScale:ℝ))*(p.x/(shotScale:ℝ))-
     (c.y/(shotScale:ℝ))*(p.y/(shotScale:ℝ)))| ≤ _
  convert h using 2; ring

/-- Per-term cost for the actual rounded channel at an arbitrary grid point.
The true coefficient and rate may range over their certified enclosures. -/
theorem retained_term_error (m : RitzReadoutMode) (hm : m ∈ modes) (j : Fin 4)
    {r c : ℂ} {d e : ℝ} (hr : ‖r‖ ≤ 1) (hd : ‖m.rate.val-r‖ ≤ d)
    (he : ‖(coefficient m j).val-c‖ ≤ e) (i : Fin 4096) :
    let b := coefficient m j
    let p := (m.next^[i.val]) unitPhase
    |(rounded b p:ℝ)/shotScale-(c*r^i.val).re| ≤
      1/(shotScale:ℝ)+‖b.val‖*(i.val*(2/(shotScale:ℝ)+2*d))+e := by
  intro b p
  have H := checked_phase_error m hm r hr hd i.isLt.le
  have u : ‖r^i.val‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hr
  have v : ‖(b.val-c)*r^i.val‖ ≤ e :=
    (norm_mul_le ..).trans ((mul_le_mul_of_nonneg_left u (norm_nonneg _)).trans (by simpa using he))
  have J : ‖b.val*p.val-c*r^i.val‖ ≤ ‖b.val‖*(i.val*(2/(shotScale:ℝ)+2*d))+e := by
    rw [show b.val*p.val-c*r^i.val = b.val*(p.val-r^i.val)+(b.val-c)*r^i.val by ring]
    exact (norm_add_le ..).trans (add_le_add ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_left H (norm_nonneg _))) v)
  have re := (Complex.abs_re_le_norm (b.val*p.val-c*r^i.val)).trans J
  rw [Complex.sub_re] at re
  exact (abs_sub_le _ (b.val*p.val).re _).trans (by linarith only [rounded_real_error b p, re])

private theorem sum_error (ms : List RitzReadoutMode) (u : RitzReadoutMode → ℤ)
    (v e : RitzReadoutMode → ℝ)
    (h : ∀ m ∈ ms, |(u m:ℝ)/shotScale-v m| ≤ e m) :
    |((ms.map u).sum:ℝ)/shotScale-(ms.map v).sum| ≤ (ms.map e).sum := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    have first := h m (by simp)
    have tail := ih (fun n hn => h n (by simp [hn]))
    simp only [List.map_cons,List.sum_cons,Int.cast_add,add_div]
    rw [add_sub_add_comm]
    exact (abs_add_le ..).trans (add_le_add first tail)

/-- Sum of all retained modes for one and the same grid cell, with four
channel errors expressed as sums of coefficient, phase and rounding costs. -/
theorem sampled_retained_error (i : Fin 4096) (r : RitzReadoutMode → ℂ)
    (c : RitzReadoutMode → Fin 4 → ℂ) (d : RitzReadoutMode → ℝ)
    (e : RitzReadoutMode → Fin 4 → ℝ)
    (hr : ∀ m ∈ modes, ‖r m‖ ≤ 1) (hd : ∀ m ∈ modes, ‖m.rate.val-r m‖ ≤ d m)
    (he : ∀ m ∈ modes, ∀ j, ‖(coefficient m j).val-c m j‖ ≤ e m j) :
    ∃ a, price i.val sqrt a (RitzSector0.sample i.val) (RitzSector1.sample i.val) = true ∧
      ∀ j, |(channel a j:ℝ)/shotScale-(modes.map (fun m => (c m j*(r m)^i.val).re)).sum| ≤
        (modes.map (fun m => 1/(shotScale:ℝ)+
          ‖(coefficient m j).val‖*(i.val*(2/(shotScale:ℝ)+2*d m))+e m j)).sum := by
  obtain ⟨a,ok,channels⟩ := sampled_channels i
  refine ⟨a,ok,?_⟩
  intro j
  rw [channels j]
  exact sum_error _ _ _ _ (fun m hm => retained_term_error m hm j (hr m hm) (hd m hm) (he m hm j) i)

end KS.Stability.RitzReadoutMode
