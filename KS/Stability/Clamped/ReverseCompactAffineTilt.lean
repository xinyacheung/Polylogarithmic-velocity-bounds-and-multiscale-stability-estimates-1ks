import KS.Stability.Estimates.CompactAffineTilt
import KS.Stability.Clamped.ReverseMovingGraphData
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
  {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}
  (W : ReverseClampedEvolution φ hφ s l d v e M f)
noncomputable def reverseAffineTiltState (A B C D : ℝ) (r : ℝ) : CellL2 :=
  let t := projIcc 0 T.val T.property r
  cellMultiplication (compactTiltJet T A B C D 0 t) (W.agePath t)
noncomputable def reverseAffineTiltCurvature (A B C D : ℝ) (r : ℝ) : CellL2 :=
  let t := projIcc 0 T.val T.property r
  let q := compactTiltJet T A B C D
  cellMultiplication (q 0 t) (W.ageCurvature r)+(2:ℝ) • cellMultiplication (q 1 t) (cellVolterra (W.ageCurvature r))+
    cellMultiplication (q 2 t) (W.agePath t)
theorem reverse_affine_tilt_graph_data (hs : 0<s) (hd : ∀ t,0<d t) (A B C D : ℝ) :
    let X := reverseAffineTiltState W A B C D
    let Z := reverseAffineTiltCurvature W A B C D
    let θ := projIcc 0 T.val T.property
    (∀ g,Continuous (fun r => inner ℝ (X r) g)) ∧ Integrable (fun r => ‖X r‖^2) (timeMeasure T) ∧
      Integrable (fun r => (d (timeReverse T (θ r)))⁻¹^4*‖Z r‖^2) (timeMeasure T) := by
  let q := compactTiltJet T A B C D
  exact ⟨reverse_moving_weighted_weak_trace W hs hd (q 0),reverse_moving_weighted_graph_integrable W hd (q 0) (q 1) (q 2)⟩
theorem reverse_affine_tilt_factor (A B C D r : ℝ) :
    let t := projIcc 0 T.val T.property r
    let m := Real.exp (A+B*t.val)
    let β := C+D*t.val
    let p := W.agePath t
    let z := W.ageCurvature r
    let Z := cellExp β z+(2*β) • cellExp β (cellVolterra z)+β^2 • cellExp β p
    reverseAffineTiltState W A B C D r=m • cellExp β p ∧ reverseAffineTiltCurvature W A B C D r=m • Z := by
  intro t m β p z Z
  let j := affineTimeTest A B C D t.val
  have hj : j 0=m • cellExpC β := by
    ext y
    change Real.exp (A+B*t.val+β*y)=Real.exp (A+B*t.val)*Real.exp (β*y)
    rw [Real.exp_add]
  have h₁ : j 1=β • j 0 := rfl
  have h₂ : j 2=β^2 • j 0 := rfl
  constructor
  · change cellMulC (j 0) p=_
    rw [hj,mulC_smul]
    rfl
  · change cellMulC (j 0) z+(2:ℝ) • cellMulC (j 1) (cellVolterra z)+cellMulC (j 2) p=_
    rw [h₁,h₂,hj]
    simp only [mulC_smul,cellExp,Z,smul_add,smul_smul]
    module
end KS.Stability