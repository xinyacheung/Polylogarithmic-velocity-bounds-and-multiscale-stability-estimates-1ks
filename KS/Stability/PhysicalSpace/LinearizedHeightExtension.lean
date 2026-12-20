import KS.Stability.PhysicalSpace.LinearizedHeight

open MeasureTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

namespace KS.Stability

/-- Time clamping for the genuine primitive, in its H¹ topology. -/
noncomputable def linearizedHeightExtend (T : ℝ≥0) (P : C(TimeInterval T, H1)) (t : ℝ) : H1 :=
  P (Set.projIcc 0 (T : ℝ) T.property t)

theorem linearizedHeightExtend_of_mem (T : ℝ≥0) (P : C(TimeInterval T, H1))
    (t : TimeInterval T) : linearizedHeightExtend T P t = P t := by
  exact congrArg P (Set.projIcc_of_mem (a := (0 : ℝ)) (b := (T : ℝ)) T.property t.property)

/-- Paste two actual primitive pieces at their common H¹ trace. -/
noncomputable def pasteLinearizedHeight (a b : ℝ≥0) (P : C(TimeInterval a, H1))
    (Q : C(TimeInterval b, H1)) (h : Q (initialTime b) = P (terminalTime a)) :
    C(TimeInterval (a + b), H1) := by
  let f := linearizedHeightExtend a P
  let g := fun t => linearizedHeightExtend b Q (t - (a : ℝ))
  have hf : Continuous f := P.continuous.comp continuous_projIcc
  have hg : Continuous g := (Q.continuous.comp continuous_projIcc).comp
    (continuous_id.sub continuous_const)
  have hc : Continuous ((Set.Iic (a : ℝ)).piecewise f g) := by
    apply Continuous.piecewise _ hf hg
    intro t ht
    have heq : t = (a : ℝ) := frontier_Iic_subset (a : ℝ) ht
    subst t
    change linearizedHeightExtend a P ((terminalTime a : TimeInterval a) : ℝ) =
      linearizedHeightExtend b Q ((a : ℝ) - a)
    rw [sub_self]
    change linearizedHeightExtend a P ((terminalTime a : TimeInterval a) : ℝ) =
      linearizedHeightExtend b Q ((initialTime b : TimeInterval b) : ℝ)
    rw [linearizedHeightExtend_of_mem, linearizedHeightExtend_of_mem]
    exact h.symm
  exact ⟨fun t => (Set.Iic (a : ℝ)).piecewise f g t, hc.comp continuous_subtype_val⟩

theorem pasteLinearizedHeight_left (a b : ℝ≥0) (P : C(TimeInterval a, H1))
    (Q : C(TimeInterval b, H1)) (h : Q (initialTime b) = P (terminalTime a))
    (t : TimeInterval (a + b)) (ht : (t : ℝ) ≤ a) :
    pasteLinearizedHeight a b P Q h t = P ⟨t, t.property.1, ht⟩ := by
  change (Set.Iic (a : ℝ)).piecewise (linearizedHeightExtend a P)
    (fun s => linearizedHeightExtend b Q (s - (a : ℝ))) t = _
  exact ((Set.Iic (a : ℝ)).piecewise_eq_of_mem (linearizedHeightExtend a P)
    (fun s => linearizedHeightExtend b Q (s - (a : ℝ))) ht).trans
    (linearizedHeightExtend_of_mem a P ⟨t, t.property.1, ht⟩)

theorem pasteLinearizedHeight_right (a b : ℝ≥0) (P : C(TimeInterval a, H1))
    (Q : C(TimeInterval b, H1)) (h : Q (initialTime b) = P (terminalTime a))
    (t : TimeInterval (a + b)) (ht : (a : ℝ) ≤ t) :
    pasteLinearizedHeight a b P Q h t = Q (tailTime t ht) := by
  rcases ht.eq_or_lt with he | hlt
  · rw [pasteLinearizedHeight_left a b P Q h t he.symm.le]
    simpa only [tailTime, terminalTime, initialTime, ← he, sub_self] using h.symm
  · change (Set.Iic (a : ℝ)).piecewise (linearizedHeightExtend a P)
      (fun s => linearizedHeightExtend b Q (s - (a : ℝ))) t = _
    exact ((Set.Iic (a : ℝ)).piecewise_eq_of_notMem (linearizedHeightExtend a P)
      (fun s => linearizedHeightExtend b Q (s - (a : ℝ))) (not_le.mpr hlt)).trans
      (linearizedHeightExtend_of_mem b Q (tailTime t ht))


end KS.Stability

