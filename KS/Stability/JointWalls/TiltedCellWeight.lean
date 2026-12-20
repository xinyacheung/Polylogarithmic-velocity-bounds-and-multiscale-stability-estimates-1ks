import KS.Stability.Reverse.ActualCellWeight
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- An actual derivative-Lipschitz coefficient on the receiving physical
wall gives a genuine conjugated clamped jet on the reference cell. -/
theorem joint_wall_tilted_cell_weight {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
    (t l w o u β : ℝ) (ht : 0<t) (hw : 0<w)
    (htI : ∀ i,t∈Icc (j i).a (j i).b)
    (hBuf : ∀ i x,x∈Icc l (l+w) →
      x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ))) :
    ∃ B A : C(ℝ,ℝ), (∀ y∈Icc (0:ℝ) 1,B y=(∑ i,(j i).observe 0 0 (l+w*y) t)+β*(l+w*y-(o+u*t))) ∧
      (∀ y,HasDerivAt B (A y) y) ∧ ∃ K : ℝ≥0,LipschitzWith K A := by
  obtain ⟨B,A,hB,hd,K,hK⟩ := reverse_actual_cell_weight j t l w ht hw htI hBuf
  let BT : C(ℝ,ℝ) := ⟨fun y => B y+β*(l+w*y-(o+u*t)),by fun_prop⟩
  let AT : C(ℝ,ℝ) := ⟨fun y => A y+β*w,by fun_prop⟩
  have der (y : ℝ) : HasDerivAt BT (AT y) y := by
    simpa only [BT,AT,ContinuousMap.coe_mk,Pi.add_def,id_eq,mul_one] using
      (hd y).add (((((hasDerivAt_id y).const_mul w).const_add l).sub_const (o+u*t)).const_mul β)
  have lip : LipschitzWith K AT := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [AT,ContinuousMap.coe_mk,Real.dist_eq,add_sub_add_right_eq_sub] using hK.dist_le_mul x y
  exact ⟨BT,AT,(fun y hy => congrArg (fun z => z+β*(l+w*y-(o+u*t))) (hB y hy)),der,K,lip⟩

end KS.Stability
