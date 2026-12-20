import KS.Stability.Ritz.ReadoutVerified
import KS.Stability.Ritz.ReadoutRealError

namespace KS.Stability.RitzReadoutMode

/-- Advance the same initial phase list up to a requested sample. -/
def phaseAt (m : List RitzReadoutMode) : ℕ → List RitzPhase → List RitzPhase
  | 0, ps => ps
  | k+1, ps => phaseAt m k (((cell m ps).map Prod.fst).getD [])

theorem checked_sample {m s i hs gs p stop} (c : Checked m s i hs gs p stop) (k : ℕ)
    (hk : k < hs.length) :
    ∃ qs a, cell m (phaseAt m k p) = some (qs,a) ∧
      price (i+k) s a (hs[k]?.getD default) (gs[k]?.getD default) = true := by
  induction c generalizing k with
  | nil => simp at hk
  | cons computed priced rest ih =>
    cases k with
    | zero => exact ⟨_, _, computed, by simpa using priced⟩
    | succ k =>
      have h := ih k (by simpa using hk)
      simpa [phaseAt, computed, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

end KS.Stability.RitzReadoutMode

namespace KS.Stability.RitzReadoutData
open RitzReadoutMode

theorem certified_sample (i : Fin 4096) :
    ∃ qs a, cell modes (phaseAt modes i.val phase0) = some (qs,a) ∧
      price i.val sqrt a (RitzSector0.sample i.val) (RitzSector1.sample i.val) = true := by
  have hi : i.val < RitzSector0.suffix0.length := RitzSector0.lengthRows.symm ▸ i.isLt
  simpa only [Nat.zero_add, RitzSector0.sample, RitzSector1.sample] using
    checked_sample checkedSuffix0 i.val hi

end KS.Stability.RitzReadoutData
