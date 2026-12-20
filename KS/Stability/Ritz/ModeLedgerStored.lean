import KS.Stability.Ritz.ModeLedger
import KS.Stability.Ritz.MomentVerified7

namespace KS.Stability.RitzModeLedger
open RitzMomentRows
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def storedEntry (n k : ℕ) : Entry :=
  let a := storedMoment n k
  ⟨n,k,a.osc,a.x,a.y,a.z,a.w⟩

theorem actual_entries : entries = (List.range 33).flatMap fun n =>
    (List.range (n+1)).map fun k => storedEntry n k := by rfl

theorem from_stored {a : Entry} (ha : a ∈ entries) :
    a.n ≤ 32 ∧ a.k ≤ a.n ∧ a = storedEntry a.n a.k := by
  rw [actual_entries] at ha
  obtain ⟨n,hn,hh⟩ := List.mem_flatMap.mp ha
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hh
  simp only [List.mem_range] at hn hk
  exact ⟨by change n ≤ 32; omega,by change k ≤ n; omega,rfl⟩

end KS.Stability.RitzModeLedger