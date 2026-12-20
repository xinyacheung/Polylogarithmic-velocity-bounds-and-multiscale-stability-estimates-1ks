import KS.Stability.JointWalls.TiltedCellWeight
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- An actual derivative-Lipschitz coefficient on the receiving physical
wall gives a genuine conjugated clamped jet on the reference cell. -/
theorem joint_wall_tilted_zero_jet {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) {p dp z : CellL2}
    (H : CellZeroTraceJet p dp z) (t l w o u β : ℝ) (ht : 0<t) (hw : 0<w)
    (htI : ∀ i,t∈Icc (j i).a (j i).b)
    (hBuf : ∀ i x,x∈Icc l (l+w) →
      x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ))) :
    ∃ B : C(ℝ,ℝ), (∀ y∈Icc (0:ℝ) 1,B y=(∑ i,(j i).observe 0 0 (l+w*y) t)+β*(l+w*y-(o+u*t))) ∧
      ∃ D Z : CellL2,C1ZeroExtension (ancestorExp B p) D Z := by
  obtain ⟨B,A,hB,hd,K,hK⟩ := joint_wall_tilted_cell_weight j t l w o u β ht hw htI hBuf
  exact ⟨B,hB,_,_,zero_trace_jet_C1 (ancestor_exp_rough_jet H B A hd hK)⟩
end KS.Stability