import KS.Stability.SeparatedScales.ReceiverStrongSlots
open Set MeasureTheory SchwartzMap
namespace KS.Stability

theorem separated_scale_receiver_strong_array (U Φ : ℝ→ℝ) (x z m k δ B : ℝ)
    (value : |(U x-m)/k^3-Φ z|≤δ) (f0 : |Φ z|≤B)
    (jet : ∀ (i : ℕ), 1 ≤ i → i ≤ 4 → |iteratedDeriv i U x/(k^3*k^i)-iteratedDeriv i Φ z|≤δ)
    (refb : ∀ (i : ℕ), 1 ≤ i → i ≤ 4 → |iteratedDeriv i Φ z|≤B) :
    let raw : Fin 5→ℝ:=![(U x-m)/k^3,deriv U x/(k^3*k),iteratedDeriv 2 U x/(k^3*k^2),
      iteratedDeriv 3 U x/(k^3*k^3),iteratedDeriv 4 U x/(k^3*k^4)]
    let RF : Fin 5→ℝ:=![Φ z,deriv Φ z,iteratedDeriv 2 Φ z,iteratedDeriv 3 Φ z,iteratedDeriv 4 Φ z]
    (∀ i,|raw i-RF i|≤δ) ∧ ∀ i,|RF i|≤B := by
  intro raw RF
  constructor
  · intro i
    fin_cases i
    · exact value
    · change |deriv U x/(k^3*k)-deriv Φ z|≤δ
      simpa only [iteratedDeriv_one,pow_one] using jet 1 (by decide) (by decide)
    · exact jet 2 (by decide) (by decide)
    · exact jet 3 (by decide) (by decide)
    · exact jet 4 (by decide) (by decide)
  · intro i
    fin_cases i
    · exact f0
    · change |deriv Φ z|≤B
      simpa only [iteratedDeriv_one] using refb 1 (by decide) (by decide)
    · exact refb 2 (by decide) (by decide)
    · exact refb 3 (by decide) (by decide)
    · exact refb 4 (by decide) (by decide)

end KS.Stability
