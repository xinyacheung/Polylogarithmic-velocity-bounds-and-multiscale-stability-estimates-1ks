import KS.Stability.Ritz.ModeLedgerStored
import KS.Stability.Ritz.ModeLedgerSample

namespace KS.Stability.RitzModeLedger
open RitzReadoutData

theorem sampled_from_stored (i : Fin 4096) (phase : ℕ → ℕ → ℂ) (c : ℕ → ℕ → Fin 4 → ℂ)
    (H : ∀ (n : ℕ), n ≤ 32 → ∀ k : Fin (n+1),
      let a := RitzMomentRows.storedMoment n k.val
      a.osc.Holds (phase n k.val) ∧ ‖phase n k.val‖ ≤ 1 ∧
        ∀ j : Fin 4, (![a.x,a.y,a.z,a.w] j).Holds (c n k.val j)) :
    ∃ b, RitzReadoutMode.price i.val sqrt b (RitzSector0.sample i.val)
      (RitzSector1.sample i.val) = true ∧ ∀ j,
      |(RitzReadoutMode.channel b j:ℝ)/shotScale -
        (entries.map (fun a => (c a.n a.k j * (phase a.n a.k)^i.val).re)).sum| ≤
        (cap j:ℝ)/10^10 := by
  have K (a : Entry) (ha : a ∈ entries) :
      ‖phase a.n a.k‖ ≤ 1 ∧ a.osc.Holds (phase a.n a.k) ∧
        ∀ j, (channel a j).Holds (c a.n a.k j) := by
    obtain ⟨hn,hk,Hs⟩ := from_stored ha
    let k : Fin (a.n+1) := ⟨a.k, Nat.lt_succ_of_le hk⟩
    obtain ⟨ho,hr,hc⟩ := H a.n hn k
    refine ⟨hr,?_,?_⟩
    · have hosc := congrArg Entry.osc Hs
      change a.osc = (RitzMomentRows.storedMoment a.n a.k).osc at hosc
      rw [hosc]
      exact ho
    · intro j
      have hh := hc j
      have eq := congrArg (fun x => channel x j) Hs
      rw [eq]
      fin_cases j <;> exact hh
  exact sampled_full_error i phase c (fun a ha => (K a ha).1)
    (fun a ha => (K a ha).2.1) (fun a ha => (K a ha).2.2)

end KS.Stability.RitzModeLedger