import KS.Stability.Reverse.JointLocalActualMarkerExists
import KS.Stability.Reverse.JointLocalMarkerSpeedCap
open Set Filter MeasureTheory
namespace KS.Stability

/-- An absolutely continuous marker of the prescribed fixed-age finite
height. Both velocity feet are chosen from the same time and birth interval. -/
def actualFiniteMarkerVelocity (H : ℝ→ℝ→ℝ) (a b h T : ℝ) (Z : ℝ→ℝ) : Prop :=
  ∀ᵐ t : ℝ,t∈Icc 0 T → ∃ l∈Icc a b,∃ u∈Icc a b,∃ θ∈Icc (0:ℝ) 1,
    (∀ z∈Icc a b,shallowForesightAction (H t) h (Z t) l≤shallowForesightAction (H t) h (Z t) z) ∧
    (∀ z∈Icc a b,shallowForesightAction (H t) h (Z t) u≤shallowForesightAction (H t) h (Z t) z) ∧
    deriv Z t=θ*((Z t-l)/h)+(1-θ)*((Z t-u)/h)

theorem reverse_joint_local_parent_grid (H : ℝ→ℝ→ℝ)
    {a b L R h T M o s : ℝ} (ab : a≤b) (hp : 0<h) (tp : 0<T) (mp : 0≤M)
    (room : Icc (L-M*T) (R+M*T)⊆Icc a b)
    (hc : ContinuousOn (Function.uncurry H) (Icc 0 T ×ˢ Icc a b))
    (lip : ∀ t∈Icc 0 T,∀ x∈Icc a b,∀ y∈Icc a b,|H t x-H t y|≤M*|x-y|) :
    ∃ Z : ℤ→ℝ→ℝ,∀ j : ℤ,o+j*s∈Icc L R → Z j 0=o+j*s ∧ AbsolutelyContinuousOnInterval (Z j) 0 T ∧
      (∀ t∈Icc 0 T,∀ u∈Icc 0 T, |Z j t-Z j u|≤M*|t-u|) ∧ actualFiniteMarkerVelocity H a b h T (Z j) := by
  classical
  have one (j : ℤ) (hj : o+j*s∈Icc L R) := reverse_joint_local_actual_marker_exists H
    (g:=o+j*s) ab hp tp mp hc (by
      intro t ht x near f hf fm
      have inside : x∈Icc a b := room ⟨by linarith [hj.1,(abs_le.mp near).1],by linarith [hj.2,(abs_le.mp near).2]⟩
      exact reverse_joint_local_marker_speed_cap (H t) hp mp inside hf (lip t ht) fm)
  let Z := fun j : ℤ => if hj : o+j*s∈Icc L R then Classical.choose (one j hj) else fun _ : ℝ => o+j*s
  refine ⟨Z,?_⟩
  intro j hj
  dsimp only [Z]
  rw [dite_eq_left hj]
  exact Classical.choose_spec (one j hj)

end KS.Stability
