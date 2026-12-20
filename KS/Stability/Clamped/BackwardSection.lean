import KS.Stability.Clamped.PhysicalSections
open Set MeasureTheory
open scoped NNReal BigOperators
namespace KS.Stability
variable {T : ℝ≥0} {n : ℕ}
def timeReverse (T : ℝ≥0) : C(TimeInterval T,TimeInterval T) :=
  ⟨fun t => ⟨T.val-t.val,sub_nonneg.mpr t.property.2,sub_le_self _ t.property.1⟩,
    (continuous_const.sub continuous_subtype_val).subtype_mk _⟩

/-- Terminal-value adjoint of the very same finite clamped system. -/
theorem clamped_backward_section (a : Fin n → Fin n → C(TimeInterval T,ℝ)) (g : Fin n → ℝ) :
    ∃ Y : ℝ → Fin n → ℝ,Y T.val=g ∧ ∀ t : TimeInterval T,∀ i,
      HasDerivAt (fun r => Y r i) (-(∑ j,a j i t*Y t.val j)) t.val := by
  let rev := timeReverse T
  let b := fun i j => (a j i).comp rev
  obtain ⟨X,h0,hX⟩ := galerkin_evolution (galerkinMatrix b) g
  let Y := fun r : ℝ => X (T.val-r)
  refine ⟨Y,by simpa only [Y,sub_self] using h0,fun t i => ?_⟩
  let u := rev t
  have inv : rev u = t := Subtype.ext (by change T.val-(T.val-t.val)=t.val; ring)
  have eqn := ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u.val (hX u))
  change HasDerivAt (fun r => X r i) (galerkinMatrix b u (X u.val) i) u.val at eqn
  rw [galerkinMatrix_apply] at eqn
  have coeff (j) : b i j u=a j i t := congrArg (a j i) inv
  simp only [coeff] at eqn
  have der : HasDerivAt (fun r : ℝ => T.val-r) (-1) t.val := by
    simpa only [zero_sub,Pi.sub_def,id_eq] using (hasDerivAt_const t.val T.val).sub (hasDerivAt_id t.val)
  simpa only [Function.comp_def,mul_neg_one,Y,u,rev,timeReverse,ContinuousMap.coe_mk] using eqn.comp t.val der

end KS.Stability