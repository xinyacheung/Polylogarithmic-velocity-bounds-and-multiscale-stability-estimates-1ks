import KS.Stability.Clamped.GreenJets
open Set MeasureTheory
open scoped ContDiff
namespace KS.Stability

theorem green_jet_bound (m : ℕ) (hm : m ≤ 2) (f : C(ℝ,ℝ)) :
    ‖greenJetRaw m (hm.trans (by decide)) f‖ ≤ 1*‖cellRestrict f‖ := by
  obtain ⟨h0,h1,h2⟩ := green_jet_chain f
  rw [one_mul]; interval_cases m <;> first | exact h2 | exact h1.trans h2 | exact h0.trans (h1.trans h2)

noncomputable def cellResolventJet (m : ℕ) (hm : m ≤ 2) : CellL2 →L[ℝ] CellL2 :=
  (greenJetRaw m (hm.trans (by decide))).extendOfNorm cellRestrict

theorem resolvent_on_continuous (m : ℕ) (hm : m ≤ 2) (f : C(ℝ,ℝ)) :
    cellResolventJet m hm (cellRestrict f)=greenJetRaw m (hm.trans (by decide)) f :=
  LinearMap.extendOfNorm_eq cell_restrict_dense ⟨1,green_jet_bound m hm⟩ f

noncomputable abbrev cellResolvent := cellResolventJet 0 (by decide)
noncomputable abbrev cellResolventD := cellResolventJet 1 (by decide)
noncomputable abbrev cellResolventD2 := cellResolventJet 2 (by decide)

theorem resolvent_energy (x y : CellL2) :
    inner ℝ (cellResolventD2 x) (cellResolventD2 y) = inner ℝ (cellResolvent x) y := by
  apply cell_restrict_dense.induction_on₂ (p := fun x y =>
    inner ℝ (cellResolventD2 x) (cellResolventD2 y) = inner ℝ (cellResolvent x) y) ?_ ?_ x y
  · apply isClosed_eq <;> fun_prop
  · intro f g
    simp only [cellResolventD2,cellResolvent,resolvent_on_continuous]
    exact green_energy_identity f g

theorem resolvent_symmetric (x y : CellL2) : inner ℝ (cellResolvent x) y=inner ℝ x (cellResolvent y) := by
  calc
    _ = inner ℝ (cellResolventD2 x) (cellResolventD2 y) := (resolvent_energy x y).symm
    _ = inner ℝ (cellResolventD2 y) (cellResolventD2 x) := real_inner_comm _ _
    _ = _ := (resolvent_energy y x).trans (real_inner_comm _ _)

theorem resolvent_jets (x : CellL2) :
    ‖cellResolvent x‖ ≤ ‖cellResolventD x‖ ∧
    ‖cellResolventD x‖ ≤ ‖cellResolventD2 x‖ ∧ ‖cellResolventD2 x‖ ≤ ‖x‖ := by
  apply cell_restrict_dense.induction_on (p := fun x =>
    ‖cellResolvent x‖ ≤ ‖cellResolventD x‖ ∧
    ‖cellResolventD x‖ ≤ ‖cellResolventD2 x‖ ∧ ‖cellResolventD2 x‖ ≤ ‖x‖) x ?_ ?_
  · exact (isClosed_le cellResolvent.continuous.norm cellResolventD.continuous.norm).inter ((isClosed_le cellResolventD.continuous.norm cellResolventD2.continuous.norm).inter (isClosed_le cellResolventD2.continuous.norm continuous_norm))
  · intro f
    simp only [cellResolvent,cellResolventD,cellResolventD2,resolvent_on_continuous]
    exact green_jet_chain f

end KS.Stability