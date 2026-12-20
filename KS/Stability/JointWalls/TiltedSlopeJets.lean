import KS.Stability.Reverse.ActualCellSlopeJets
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
theorem joint_wall_tilted_cell_slope_jets {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (t l w o u β : ℝ) (ht : 0<t) (hw : 0<w)
    (htI : ∀ i,t∈Icc (j i).a (j i).b)
    (buf : ∀ i x,x∈Icc l (l+w) → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
      Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ)))
    (B A : C(ℝ,ℝ)) (hB : ∀ y,HasDerivAt B (A y) y)
    (hb : ∀ y∈Icc (0:ℝ) 1,B y=(∑ i,(j i).observe 0 0 (l+w*y) t)+β*(l+w*y-(o+u*t))) :
    let S := fun x => deriv (fun ξ => ∑ i,(j i).observe 0 0 ξ t) x+β
    ∀ᵐ y ∂cellMeasure,A y=w*S (l+w*y) ∧ deriv (A:ℝ → ℝ) y=w^2*deriv S (l+w*y) := by
  intro S
  let B₀ : C(ℝ,ℝ) := ⟨fun y => B y-β*(l+w*y-(o+u*t)),by fun_prop⟩
  let A₀ : C(ℝ,ℝ) := ⟨fun y => A y-β*w,by fun_prop⟩
  have der (y : ℝ) : HasDerivAt B₀ (A₀ y) y := by
    simpa only [B₀,A₀,ContinuousMap.coe_mk,Pi.sub_def,id_eq,mul_one] using
      (hB y).sub (((((hasDerivAt_id y).const_mul w).const_add l).sub_const (o+u*t)).const_mul β)
  have he (y : ℝ) (hy : y∈Icc (0:ℝ) 1) : B₀ y=∑ i,(j i).observe 0 0 (l+w*y) t := by
    change B y-_=_
    rw [hb y hy,add_sub_cancel_right]
  filter_upwards [reverse_actual_cell_slope_jets j t l w ht hw htI buf B₀ A₀ der he] with y H
  obtain ⟨h₁,h₂⟩ := H
  change A y-β*w=_ at h₁
  refine ⟨by dsimp only [S];linarith only [h₁],?_⟩
  change deriv (fun z => A z-β*w) y=_ at h₂
  rw [deriv_sub_const] at h₂
  simpa only [S,deriv_add_const] using h₂
end KS.Stability