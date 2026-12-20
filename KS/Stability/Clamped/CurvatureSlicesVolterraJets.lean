import KS.Stability.Clamped.CurvatureSlicesVolterra

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology
namespace KS.Stability

theorem primitive_green_second (q : C(ℝ,ℝ)) :
    primitiveC (greenJetC 2 (by decide) q)=greenJetC 1 (by decide) q := by
  obtain ⟨hg,_,_,hd0,_,_⟩ := clamped_green_inverse q.continuous
  ext y
  change (∫ x in (0:ℝ)..y,iteratedDeriv 2 (cellGreen q) x)=
    iteratedDeriv 1 (cellGreen q) y
  rw [iteratedDeriv_one]
  have hd (x : ℝ) : HasDerivAt (deriv (cellGreen q)) (iteratedDeriv 2 (cellGreen q) x) x := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using
      ((hg.of_le (show (2:ℕ∞ω) ≤ 4 by decide)).differentiable_deriv_two x).hasDerivAt
  simpa only [hd0,sub_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := y) (fun x _ => hd x)
    ((hg.continuous_iteratedDeriv 2 (by decide)).intervalIntegrable ..)

theorem primitive_green_first (q : C(ℝ,ℝ)) :
    primitiveC (greenJetC 1 (by decide) q)=greenJetC 0 (by decide) q := by
  obtain ⟨hg,h0,_,_,_,_⟩ := clamped_green_inverse q.continuous
  ext y
  change (∫ x in (0:ℝ)..y,iteratedDeriv 1 (cellGreen q) x)=
    iteratedDeriv 0 (cellGreen q) y
  rw [iteratedDeriv_one,iteratedDeriv_zero]
  simpa only [h0,sub_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := y)
    (fun x _ => (hg.differentiable (by decide) x).hasDerivAt)
    ((hg.continuous_deriv (by decide)).intervalIntegrable ..)

/-- The left primitive recovers the first derivative of the same clamped
Green solution, for every L² input. -/
theorem volterra_resolventD2 (z : CellL2) :
    cellVolterra (cellResolventD2 z)=cellResolventD z := by
  apply cell_restrict_dense.induction_on
    (p := fun z => cellVolterra (cellResolventD2 z)=cellResolventD z) z
    (isClosed_eq (by fun_prop) (by fun_prop))
  intro q
  simp only [cellResolventD2,cellResolventD,resolvent_on_continuous,
    greenJetRaw,LinearMap.comp_apply,volterra_on_continuous,primitive_green_second]

theorem volterra_resolventD (z : CellL2) :
    cellVolterra (cellResolventD z)=cellResolvent z := by
  apply cell_restrict_dense.induction_on
    (p := fun z => cellVolterra (cellResolventD z)=cellResolvent z) z
    (isClosed_eq (by fun_prop) (by fun_prop))
  intro q
  simp only [cellResolventD,cellResolvent,resolvent_on_continuous,
    greenJetRaw,LinearMap.comp_apply,volterra_on_continuous,primitive_green_first]

theorem volterra_sq_resolventD2 (z : CellL2) :
    cellVolterra (cellVolterra (cellResolventD2 z))=cellResolvent z := by
  rw [volterra_resolventD2,volterra_resolventD]

end KS.Stability
