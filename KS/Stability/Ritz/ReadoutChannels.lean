import KS.Stability.Ritz.ReadoutTrajectory

namespace KS.Stability.RitzReadoutMode

def channel (a : RitzReadoutSum) : Fin 4 → ℤ := ![a.x,a.y,a.z,a.w]
def coefficient (m : RitzReadoutMode) : Fin 4 → RitzPhase := ![m.x,m.y,m.z,m.w]

theorem cell_channel (ms : List RitzReadoutMode) (p : RitzReadoutMode → RitzPhase)
    {qs a} (ok : cell ms (ms.map p) = some (qs,a)) (j : Fin 4) :
    channel a j = (ms.map (fun v => rounded (coefficient v j) (p v))).sum := by
  induction ms generalizing qs a with
  | nil =>
    simp [cell] at ok
    obtain ⟨_,rfl⟩ := ok
    fin_cases j <;> rfl
  | cons v vs ih =>
    simp only [List.map_cons,cell] at ok
    split at ok
    · contradiction
    next =>
      cases ht : cell vs (vs.map p) with
      | none => simp [ht] at ok
      | some qr =>
        obtain ⟨rs,b⟩ := qr
        have tail := ih ht
        simp [ht] at ok
        obtain ⟨_,rfl⟩ := ok
        simp only [List.map_cons,List.sum_cons,←tail]
        fin_cases j <;> simp [channel,coefficient,update,add_comm]

/-- Every retained coefficient is multiplied by its own iterated phase
at the same physical cell index before the integer readout is compared. -/
theorem sampled_channels (i : Fin 4096) :
    ∃ a, price i.val RitzReadoutData.sqrt a (RitzSector0.sample i.val)
        (RitzSector1.sample i.val) = true ∧
      ∀ j, channel a j = (RitzReadoutData.modes.map (fun m =>
        rounded (coefficient m j) ((m.next^[i.val]) RitzReadoutData.unitPhase))).sum := by
  obtain ⟨qs,a,ok,cp⟩ := RitzReadoutData.certified_sample i
  rw [RitzReadoutData.physical_phase_indices _ i.isLt.le] at ok
  exact ⟨a,cp,fun j => cell_channel _ _ ok j⟩

end KS.Stability.RitzReadoutMode
