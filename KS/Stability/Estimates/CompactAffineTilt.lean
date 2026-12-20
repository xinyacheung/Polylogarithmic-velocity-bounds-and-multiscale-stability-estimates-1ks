import KS.Stability.Estimates.AffineTimeTestJet
import KS.Stability.Estimates.MovingWeightedGraphData
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
noncomputable def compactTiltJet (T : ℝ≥0) (A B C D : ℝ) (i : Fin 3) : C(TimeInterval T,CellCoeffs) :=
  ⟨fun t => restrictTriple (affineTimeTest A B C D t.val) i,by
    have H := (affine_time_test_compact_jet A B C D).2
    have h : Continuous (fun t => restrictTriple (affineTimeTest A B C D t)) :=
      continuous_iff_continuousAt.mpr fun t => (H t).continuousAt
    exact ((continuous_apply i).comp h).comp continuous_subtype_val⟩
variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
  {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}
  (W : ClampedEvolution φ hφ s l d v e M f)
noncomputable def affineTiltState (A B C D : ℝ) (r : ℝ) : CellL2 :=
  let t := projIcc 0 T.val T.property r
  cellMultiplication (compactTiltJet T A B C D 0 t) (W.path t)
noncomputable def affineTiltCurvature (A B C D : ℝ) (r : ℝ) : CellL2 :=
  let t := projIcc 0 T.val T.property r
  let q := compactTiltJet T A B C D
  cellMultiplication (q 0 t) (W.curvature r)+(2:ℝ) • cellMultiplication (q 1 t) (cellVolterra (W.curvature r))+
    cellMultiplication (q 2 t) (W.path t)
theorem affine_tilt_graph_data (hs : 0<s) (hd : ∀ t,0<d t) (A B C D : ℝ) :
    let X := affineTiltState W A B C D
    let Z := affineTiltCurvature W A B C D
    let θ := projIcc 0 T.val T.property
    (∀ g,Continuous (fun r => inner ℝ (X r) g)) ∧ Integrable (fun r => ‖X r‖^2) (timeMeasure T) ∧
      Integrable (fun r => (d (θ r))⁻¹^4*‖Z r‖^2) (timeMeasure T) := by
  let q := compactTiltJet T A B C D
  exact ⟨moving_weighted_weak_trace W hs hd (q 0),moving_weighted_graph_integrable W hd (q 0) (q 1) (q 2)⟩
theorem affine_tilt_factor (A B C D r : ℝ) :
    let t := projIcc 0 T.val T.property r
    let m := Real.exp (A+B*t.val)
    let β := C+D*t.val
    let p := W.path t
    let z := W.curvature r
    let Z := cellExp β z+(2*β) • cellExp β (cellVolterra z)+β^2 • cellExp β p
    affineTiltState W A B C D r=m • cellExp β p ∧ affineTiltCurvature W A B C D r=m • Z := by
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