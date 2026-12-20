import KS.Stability.Estimates.WeakTerminalDissipation
open Set Filter MeasureTheory intervalIntegral
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Raising the rate by m reserves m times the spacetime mass in the same
estimate, without an iteration loss or a factor proportional to the window. -/
theorem strengthened_davies_graph (u : ℝ → CellL2) (D : ℝ → ℝ)
    (T L m : ℝ) (hT : 0≤T) (hL : 0≤L) (hm : 0≤m)
    (hw : ∀ z,Continuous (fun r => inner ℝ (u r) z))
    (hE : IntervalIntegrable (fun r => ‖u r‖^2) volume 0 T)
    (hD : IntervalIntegrable D volume 0 T) (hD0 : ∀ t,0≤D t)
    (H : ∀ t,0≤t → t<T → ‖u t‖^2-‖u 0‖^2+(∫ r in 0..t,D r)≤L*(∫ r in 0..t,‖u r‖^2)) :
    ∀ b ∈ Icc 0 T,‖u b‖^2+(∫ r in 0..b,D r+m*‖u r‖^2)≤‖u 0‖^2*Real.exp ((L+m)*b) := by
  apply weak_terminal_dissipation u _ T (L+m) hT (add_nonneg hL hm) hw hE
    (hD.add (hE.const_mul m)) (fun t => add_nonneg (hD0 t) (mul_nonneg hm (sq_nonneg _)))
  intro t ht hb
  have Hs : uIcc 0 t ⊆ uIcc 0 T := by rw [uIcc_of_le ht,uIcc_of_le hT]; exact Icc_subset_Icc_right hb.le
  rw [intervalIntegral.integral_add (hD.mono_set Hs) ((hE.mono_set Hs).const_mul m),
    intervalIntegral.integral_const_mul,add_mul]
  linarith only [H t ht hb]
end KS.Stability