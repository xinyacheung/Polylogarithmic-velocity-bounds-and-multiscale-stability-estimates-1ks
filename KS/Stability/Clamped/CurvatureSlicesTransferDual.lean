import KS.Stability.Clamped.CurvatureSlicesVolterraJets

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- Right primitive, used only as a spatial test. -/
noncomputable def cellRightPrimitiveC (q : C(ℝ,ℝ)) : C(ℝ,ℝ) :=
  ⟨fun x => primitiveC q 1-primitiveC q x,
    continuous_const.sub (primitiveC q).continuous⟩

theorem right_primitive_deriv (q : C(ℝ,ℝ)) (x : ℝ) :
    HasDerivAt (cellRightPrimitiveC q) (-q x) x := by
  change HasDerivAt (fun y => primitiveC q 1-cellPrimitive q y) (-q x) x
  exact (cell_primitive_deriv q.continuous x).const_sub (primitiveC q 1)

theorem right_primitive_at_one (q : C(ℝ,ℝ)) : cellRightPrimitiveC q 1=0 := by
  simp only [cellRightPrimitiveC,ContinuousMap.coe_mk,sub_self]

theorem right_primitive_smooth {q : C(ℝ,ℝ)} {n : ℕ}
    (hq : ContDiff ℝ n (q : ℝ → ℝ)) :
    ContDiff ℝ (n+1 : ℕ) (cellRightPrimitiveC q : ℝ → ℝ) := by
  exact contDiff_const.sub (cell_primitive_smooth hq)

/-- Exact Volterra adjoint formula on continuous inputs; both true endpoint
terms vanish, at 0 for the left primitive and at 1 for the right primitive. -/
theorem volterra_duality_continuous (p q : C(ℝ,ℝ)) :
    inner ℝ (cellVolterra (cellRestrict p)) (cellRestrict q)=
      inner ℝ (cellRestrict p) (cellRestrict (cellRightPrimitiveC q)) := by
  rw [volterra_on_continuous]
  rw [cell_inner_from_reps (cell_restrict_ae _).symm (cell_restrict_ae q).symm,
    cell_inner_from_reps (cell_restrict_ae p).symm (cell_restrict_ae _).symm]
  let a := fun x => p x*cellRightPrimitiveC q x
  let b := fun x => primitiveC p x*q x
  have ha : Continuous a := p.continuous.mul (cellRightPrimitiveC q).continuous
  have hb : Continuous b := (primitiveC p).continuous.mul q.continuous
  have hd (x : ℝ) : HasDerivAt (fun y => primitiveC p y*cellRightPrimitiveC q y)
      (a x-b x) x := by
    convert (cell_primitive_deriv p.continuous x).mul (right_primitive_deriv q x) using 1
    · rfl
    · dsimp [a,b,primitiveC]; ring
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (fun x _ => hd x) ((ha.sub hb).intervalIntegrable ..)
  rw [intervalIntegral.integral_sub (ha.intervalIntegrable ..) (hb.intervalIntegrable ..)] at H
  have h0 : primitiveC p 0=0 := by simp [primitiveC,cellPrimitive]
  rw [right_primitive_at_one,h0,mul_zero,zero_mul,sub_self] at H
  exact (sub_eq_zero.mp H).symm

theorem volterra_duality (z : CellL2) (q : C(ℝ,ℝ)) :
    inner ℝ (cellVolterra z) (cellRestrict q)=
      inner ℝ z (cellRestrict (cellRightPrimitiveC q)) := by
  apply cell_restrict_dense.induction_on
    (p := fun z => inner ℝ (cellVolterra z) (cellRestrict q)=
      inner ℝ z (cellRestrict (cellRightPrimitiveC q))) z
    (isClosed_eq (by fun_prop) (by fun_prop))
  exact fun p => volterra_duality_continuous p q

theorem volterra_sq_duality (z : CellL2) (q : C(ℝ,ℝ)) :
    inner ℝ (cellVolterra (cellVolterra z)) (cellRestrict q)=
      inner ℝ z (cellRestrict (cellRightPrimitiveC (cellRightPrimitiveC q))) := by
  rw [volterra_duality,volterra_duality]

theorem right_double_primitive_jets (q : C(ℝ,ℝ)) :
    let g := cellRightPrimitiveC (cellRightPrimitiveC q)
    ContDiff ℝ 2 (g : ℝ → ℝ) ∧ iteratedDeriv 2 (g : ℝ → ℝ)=q ∧
      g 1=0 ∧ deriv (g : ℝ → ℝ) 1=0 := by
  intro g
  have hq : ContDiff ℝ 1 (cellRightPrimitiveC q : ℝ → ℝ) :=
    right_primitive_smooth (n := 0) (contDiff_zero.mpr q.continuous)
  have hg : ContDiff ℝ 2 (g : ℝ → ℝ) := right_primitive_smooth hq
  have d1 : deriv (g : ℝ → ℝ)=fun x => -cellRightPrimitiveC q x :=
    funext (fun x => (right_primitive_deriv _ x).deriv)
  have d2 : iteratedDeriv 2 (g : ℝ → ℝ)=q := by
    rw [iteratedDeriv_succ,iteratedDeriv_one,d1]
    funext x
    exact ((right_primitive_deriv q x).neg.congr_deriv (neg_neg (q x))).deriv
  exact ⟨hg,d2,right_primitive_at_one _,by simp only [d1,right_primitive_at_one,neg_zero]⟩

end KS.Stability
