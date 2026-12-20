import KS.Stability.Reverse.JointLocalActionPathAE
import Mathlib.Analysis.Calculus.Deriv.Shift
open Set Filter MeasureTheory
open scoped NNReal
namespace KS.Stability

/-- Shift the native physical clock to the already fixed marker base.
The a.e. statement and derivative use translation of Lebesgue measure. -/
theorem reverse_joint_local_track_time_shift (H : ℝ→ℝ→ℝ) (Z : ℝ→ℝ)
    {s t T a b h A : ℝ} (K : ℝ≥0)
    (zl : LipschitzOnWith K Z (Icc (s+t) (s+T)))
    (track : ∀ᵐ τ ∂(volume.restrict (Ioc (s+t) (s+T))),
      ∃ l∈Icc a b,∃ r∈Icc a b,
      (∀ q∈Icc a b,shallowForesightAction (H τ) h (Z τ) l≤shallowForesightAction (H τ) h (Z τ) q) ∧
      (∀ q∈Icc a b,shallowForesightAction (H τ) h (Z τ) r≤shallowForesightAction (H τ) h (Z τ) q) ∧
      A≤((Z τ-l)/h-(Z τ-r)/h)/2 ∧ |deriv Z τ-((Z τ-l)/h+(Z τ-r)/h)/2|≤A/4) :
    let G := fun u => H (s+u)
    let X := fun u => Z (s+u)
    LipschitzOnWith K X (Icc t T) ∧
    ∀ᵐ τ ∂(volume.restrict (Ioc t T)),
      ∃ l∈Icc a b,∃ r∈Icc a b,
      (∀ q∈Icc a b,shallowForesightAction (G τ) h (X τ) l≤shallowForesightAction (G τ) h (X τ) q) ∧
      (∀ q∈Icc a b,shallowForesightAction (G τ) h (X τ) r≤shallowForesightAction (G τ) h (X τ) q) ∧
      A≤((X τ-l)/h-(X τ-r)/h)/2 ∧ |deriv X τ-((X τ-l)/h+(X τ-r)/h)/2|≤A/4 := by
  intro G X
  constructor
  · apply LipschitzOnWith.of_dist_le_mul; intro u hu v hv
    have mov (y : ℝ) (hy : y∈Icc t T) : s+y∈Icc (s+t) (s+T) := by constructor <;> linarith only [hy.1,hy.2]
    simpa only [Real.dist_eq,add_sub_add_left_eq_sub] using zl.dist_le_mul _ (mov u hu) _ (mov v hv)
  · rw [ae_restrict_iff' measurableSet_Ioc] at track ⊢
    have pulled := (measurePreserving_add_left (volume : Measure ℝ) s).quasiMeasurePreserving.tendsto_ae.eventually track
    filter_upwards [pulled] with u hit hu
    have m : s+u∈Ioc (s+t) (s+T) := by constructor <;> linarith only [hu.1,hu.2]
    simpa only [G,X,deriv_comp_const_add] using hit m

end KS.Stability
