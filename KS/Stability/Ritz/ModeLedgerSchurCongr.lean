import KS.Stability.Ritz.ModeLedgerCutoff
import KS.Stability.Ritz.ActualHighModes

open MeasureTheory Set
namespace KS.Stability.RitzModeLedger
open RitzFiniteFields

theorem schur_congr_ae (V D : ℝ → ℝ) (odd : Bool) {f g : ℝ → ℝ} (eq : f=ᵐ[ritzHalfMeasure] g) :
    schurValue V D f odd=schurValue V D g odd := by
  have move (u : ℝ → ℝ) : (∫ s,u s*f s ∂ritzHalfMeasure)=(∫ s,u s*g s ∂ritzHalfMeasure) :=
    integral_congr_ae (eq.mono (fun x hx => congrArg (u x * ·) hx))
  unfold schurValue
  simp_rw [move]

theorem half_cutoff_agrees (g : ℝ → ℝ) (V D : ℝ → ℝ) (odd : Bool) :
    schurValue V D ((Iic (32:ℝ)).indicator g) odd=schurValue V D (cutoff g) odd := by
  apply schur_congr_ae
  have pos : ∀ᵐ x ∂ritzHalfMeasure,x∈Ioi (0:ℝ) := ae_restrict_mem measurableSet_Ioi
  filter_upwards [pos] with x hx
  by_cases less : x≤32
  · have H : x∈supportInterval := ⟨hx,less⟩
    simp [cutoff,H,less]
  · have H : x∉supportInterval := fun q => less q.2
    simp [cutoff,H,less]

end KS.Stability.RitzModeLedger