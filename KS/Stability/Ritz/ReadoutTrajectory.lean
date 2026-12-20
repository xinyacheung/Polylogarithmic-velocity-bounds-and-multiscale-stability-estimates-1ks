import KS.Stability.Ritz.ReadoutSample

namespace KS.Stability.RitzReadoutMode

theorem phaseAt_succ_last (m : List RitzReadoutMode) (n : ℕ) (ps : List RitzPhase) :
    phaseAt m (n+1) ps = ((cell m (phaseAt m n ps)).map Prod.fst).getD [] := by
  induction n generalizing ps with
  | zero => rfl
  | succ n ih => exact ih _

theorem cell_mode_steps (m : List RitzReadoutMode) (p : RitzReadoutMode → RitzPhase)
    {qs a} (ok : cell m (m.map p) = some (qs,a)) :
    qs = m.map (fun v => v.next (p v)) ∧
      ∀ v ∈ m, (p v).x^2 + (p v).y^2 ≤ 4*shotScale^2 := by
  induction m generalizing qs a with
  | nil => simpa [cell] using congrArg (Option.map Prod.fst) ok.symm
  | cons v vs ih =>
    simp only [List.map_cons,cell] at ok
    split at ok
    · contradiction
    next h =>
      cases ht : cell vs (vs.map p) with
      | none => simp [ht] at ok
      | some qr =>
        obtain ⟨rs,b⟩ := qr
        have tail := ih ht
        simp [ht] at ok
        obtain ⟨rfl,rfl⟩ := ok
        exact ⟨by simp [tail.1], by simpa using And.intro (le_of_not_gt h) tail.2⟩

end KS.Stability.RitzReadoutMode

namespace KS.Stability.RitzReadoutData
open RitzReadoutMode

def unitPhase : RitzPhase := ⟨shotScale,0⟩

theorem physical_phase_indices (k : ℕ) (hk : k ≤ 4096) :
    phaseAt modes k phase0 = modes.map (fun m => (m.next^[k]) unitPhase) := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    obtain ⟨qs,a,ok,_⟩ := certified_sample ⟨k,by omega⟩
    have shape := ih (by omega)
    have hs := cell_mode_steps modes (fun m => (m.next^[k]) unitPhase) (shape ▸ ok)
    rw [phaseAt_succ_last,ok]
    simpa [Function.iterate_succ_apply'] using hs.1

theorem checked_phase_cap (m : RitzReadoutMode) (hm : m ∈ modes) {k : ℕ} (hk : k < 4096) :
    ‖((m.next^[k]) unitPhase).val‖ ≤ 2 := by
  obtain ⟨qs,a,ok,_⟩ := certified_sample ⟨k,hk⟩
  have shape := physical_phase_indices k hk.le
  let p := (m.next^[k]) unitPhase
  have cap : p.x^2+p.y^2 ≤ 4*shotScale^2 :=
    (cell_mode_steps modes (fun v => (v.next^[k]) unitPhase) (shape ▸ ok)).2 m hm
  have realCap : (p.x:ℝ)^2+(p.y:ℝ)^2 ≤ 4*(shotScale:ℝ)^2 := by exact_mod_cast cap
  have pos : (0:ℝ) < shotScale := by exact_mod_cast shot_scale_pos
  have hc : ‖p.val‖^2 ≤ 4 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change (p.x / (shotScale:ℝ)) * (p.x / (shotScale:ℝ)) +
      (p.y / (shotScale:ℝ)) * (p.y / (shotScale:ℝ)) ≤ 4
    field_simp
    nlinarith only [realCap]
  change ‖p.val‖ ≤ 2
  nlinarith only [hc, norm_nonneg p.val]

/-- Drift from a contractive true phase, charged only linearly in the index.
The cap comes from the actual checked grid, including its initial phase. -/
theorem checked_phase_error (m : RitzReadoutMode) (hm : m ∈ modes) (r : ℂ)
    (hr : ‖r‖ ≤ 1) {d : ℝ} (hd : ‖m.rate.val-r‖ ≤ d) {k : ℕ} (hk : k ≤ 4096) :
    ‖((m.next^[k]) unitPhase).val-r^k‖ ≤ k*(2/(shotScale:ℝ)+2*d) := by
  let A := fun j : ℕ => ((m.next^[j]) unitPhase).val
  have start : ‖A 0 - (1:ℂ)‖ ≤ 0 := by
    have pos : (shotScale:ℝ) ≠ 0 := by exact_mod_cast shot_scale_pos.ne'
    have hu : unitPhase.val = 1 := Complex.ext (by simp [unitPhase, RitzPhase.val, pos])
      (by simp [unitPhase, RitzPhase.val])
    simp [A, hu]
  have step (i : ℕ) (_ : i < k) : ‖A (i+1)-A i*m.rate.val‖ ≤ 2/(shotScale:ℝ) := by
    rw [show A (i+1) = (m.next ((m.next^[i]) unitPhase)).val by simp [A,Function.iterate_succ_apply']]
    exact RitzPhase.step_error _ ⟨⟨m.rate.x,0⟩,⟨m.rate.y,0⟩⟩
  simpa [A] using ritz_oscillator k hr start hd
    (fun i hi => checked_phase_cap m hm (lt_of_lt_of_le hi hk)) step

end KS.Stability.RitzReadoutData
