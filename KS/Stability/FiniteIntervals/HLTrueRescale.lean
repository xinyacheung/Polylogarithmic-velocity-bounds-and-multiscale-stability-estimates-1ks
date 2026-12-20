import KS.Stability.FiniteIntervals.ProtectedHLMinimum
import KS.Stability.FiniteIntervals.ProtectedHLSlowHeight
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Exact change of physical birth interval, target and action. The same
finite minimizer is pushed forward by the affine spatial coordinate. -/
theorem finite_HL_value_rescale (H : ℝ → ℝ) (hH : Continuous H)
    (x₀ r L τ l h x : ℝ) (hr : 0<r) (hL : 0<L) (hτ : 0<τ) (hlh : l≤h) :
    let X := fun z => x₀+r*(L*z)
    finiteProtectedHLValue (fun z => (r^2/L)*H (X z)) l h τ x=
      (r^2/L)*finiteProtectedHLValue H (X l) (X h) (r^4*(L*τ)) (X x) := by
  intro X
  let A := fun z => (r^2/L)*H (X z)
  have cp : Continuous X := by dsimp [X]; fun_prop
  have act (z : ℝ) : shallowForesightAction A τ x z=
      (r^2/L)*shallowForesightAction H (r^4*(L*τ)) (X x) (X z) := by
    unfold shallowForesightAction
    dsimp [A,X]
    field_simp [hr.ne',hL.ne',hτ.ne']; ring
  have C : Continuous (shallowForesightAction A τ x) := by
    unfold shallowForesightAction
    exact (continuous_const.mul (hH.comp cp)).add (((continuous_const.sub continuous_id).pow 2).div_const _)
  obtain ⟨y,hy,minim⟩ := isCompact_Icc.exists_isMinOn ⟨l,le_rfl,hlh⟩ C.continuousOn
  have ord : StrictMono X := by
    intro u v huv
    dsimp [X]; gcongr
  have mem : X y∈Icc (X l) (X h) := ⟨ord.monotone hy.1,ord.monotone hy.2⟩
  have minX (w : ℝ) (hw : w∈Icc (X l) (X h)) : shallowForesightAction H (r^4*(L*τ)) (X x) (X y)≤
      shallowForesightAction H (r^4*(L*τ)) (X x) w := by
    let z := (w-x₀)/(r*L)
    have ez : X z=w := by dsimp [X,z]; field_simp [hr.ne',hL.ne']; ring
    have hz : z∈Icc l h := ⟨ord.le_iff_le.mp (by rw [ez]; exact hw.1),ord.le_iff_le.mp (by rw [ez]; exact hw.2)⟩
    have P := minim hz
    change shallowForesightAction A τ x y≤shallowForesightAction A τ x z at P
    rw [act,act,ez] at P
    exact (mul_le_mul_iff_right₀ (by positivity : 0<r^2/L)).mp P
  rw [finiteProtectedHLValue_eq_of_min hy (fun z hz => minim hz),
    finiteProtectedHLValue_eq_of_min mem minX]
  exact act y
end KS.Stability