import KS.Stability.Reverse.ActualWeightedZeroJet
import KS.Stability.Reverse.PhysicalZeroJet
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Different admissible coefficient extensions give the same physical
conjugated trajectory, including both clamped traces. -/
theorem joint_wall_tilted_canonical_field {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) {p dp z D Z : CellL2}
    (H₀ : C1ZeroExtension p dp z) (B : C(ℝ,ℝ))
    (H : C1ZeroExtension (ancestorExp B p) D Z) (t l w o u β : ℝ) (hw : 0<w)
    (hb : ∀ y∈Icc (0:ℝ) 1,B y=(∑ i,(j i).observe 0 0 (l+w*y) t)+β*(l+w*y-(o+u*t))) :
    (fun x : ℝ => (Real.sqrt w)⁻¹*jetRep Z ((x-l)/w))=
      fun x => Real.exp ((∑ i,(j i).observe 0 0 x t)+β*(x-(o+u*t)))*((Real.sqrt w)⁻¹*jetRep z ((x-l)/w)) := by
  let g := fun y : ℝ => Real.exp (B y)*jetRep z y
  have E : (jetRep Z:ℝ → ℝ) =ᵐ[cellMeasure] g := by
    filter_upwards [H.valueRep,H₀.valueRep,cell_mulC_ae (ancestorExpC B) p] with y H R Q
    change (cellMulC (ancestorExpC B) p) y=jetRep Z y at H
    rw [←H,Q,R]
    rfl
  change _ =ᵐ[volume.restrict (Ioc (0:ℝ) 1)] _ at E
  have C : Continuous g := (Real.continuous_exp.comp B.continuous).mul (jetRep z).continuous
  have eq := Measure.eqOn_Ioc_of_ae_eq volume E (jetRep Z).continuous.continuousOn C.continuousOn
  funext x
  let y := (x-l)/w
  have X : l+w*y=x := by dsimp only [y];field_simp;ring
  by_cases k : y∈Ioc (0:ℝ) 1
  · have hb' := hb y (mem_Icc_of_Ioc k)
    rw [X] at hb'
    change (Real.sqrt w)⁻¹*jetRep Z y=Real.exp _*((Real.sqrt w)⁻¹*jetRep z y)
    rw [eq k]
    dsimp only [g]
    rw [hb']
    ring
  · have outside : y≤0 ∨ 1≤y := by
      by_cases h : y≤0
      · exact Or.inl h
      · exact Or.inr (le_of_not_ge (fun u => k ⟨lt_of_not_ge h,u⟩))
    change (Real.sqrt w)⁻¹*jetRep Z y=Real.exp _*((Real.sqrt w)⁻¹*jetRep z y)
    rw [(H.outside y outside).1,(H₀.outside y outside).1]
    simp

end KS.Stability
