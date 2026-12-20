import KS.Stability.Reverse.JointFlankWallGauge
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Pull a qualified physical log gauge to the reference cell. Both
spatial slope slots refer to the original physical coefficient. -/
theorem reverse_joint_reference_gauge (F S : ℝ → ℝ) (l w : ℝ) (hw : 0<w)
    (b : C(ℝ,ℝ)) (eb : EqOn b F (Icc l (l+w))) (db : Differentiable ℝ b)
    (sb : EqOn (deriv b) S (Icc l (l+w))) {k : ℝ≥0} (lk : LipschitzWith k (deriv b)) :
    ∃ B A : C(ℝ,ℝ),(∀ y∈Icc (0:ℝ) 1,B y=F (l+w*y)) ∧ (∀ y,HasDerivAt B (A y) y) ∧
      (∃ J : ℝ≥0,LipschitzWith J A) ∧
      ∀ᵐ y ∂cellMeasure,A y=w*S (l+w*y) ∧ deriv (A:ℝ → ℝ) y=w^2*deriv S (l+w*y) := by
  let X := fun y : ℝ => l+w*y
  let B := ancestorPhysical b l w
  let A : C(ℝ,ℝ) := ⟨fun y => deriv b (X y)*w,(lk.continuous.comp (by dsimp [X]; fun_prop)).mul continuous_const⟩
  have DX (y : ℝ) : HasDerivAt X w y := by
    simpa only [X,id_eq,mul_one] using ((hasDerivAt_id y).const_mul w).const_add l
  have M (y : ℝ) (hy : y∈Icc (0:ℝ) 1) : X y∈Icc l (l+w) :=
    ⟨by dsimp [X]; linarith [mul_nonneg hw.le hy.1],by dsimp [X]; linarith [mul_le_mul_of_nonneg_left hy.2 hw.le]⟩
  have maps (y : ℝ) (hy : y∈Ioo (0:ℝ) 1) : X y∈Ioo l (l+w) :=
    ⟨by dsimp [X]; linarith [mul_pos hw hy.1],by dsimp [X]; linarith [mul_lt_mul_of_pos_left hy.2 hw]⟩
  let W : ℝ≥0 := ⟨w,hw.le⟩
  have LX : LipschitzWith W X := LipschitzWith.of_dist_le_mul fun x y => by
    dsimp [X]; rw [Real.dist_eq,Real.dist_eq,show l+w*x-(l+w*y)=w*(x-y) by ring,abs_mul,abs_of_pos hw]; rfl
  have LA : LipschitzWith (W*(k*W)) A := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have H := (lk.comp LX).dist_le_mul x y
    change dist (deriv b (X x)) (deriv b (X y)) ≤ _ at H
    change dist (deriv b (X x)*w) (deriv b (X y)*w)≤_
    rw [Real.dist_eq,←sub_mul,abs_mul,abs_of_pos hw]
    rw [Real.dist_eq] at H
    exact (mul_le_mul_of_nonneg_right H hw.le).trans_eq (by change ((k:ℝ)*w*dist x y)*w=w*((k:ℝ)*w)*dist x y; ring)
  refine ⟨B,A,(fun y hy => eb (M y hy)),(fun y => (db (X y)).hasDerivAt.comp y (DX y)),⟨_,LA⟩,?_⟩
  have yr : ∀ᵐ y ∂cellMeasure,y∈Ioo (0:ℝ) 1 := by
    change ∀ᵐ y ∂(volume.restrict (Ioc (0:ℝ) 1)),_
    rw [←restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have mp : QuasiMeasurePreserving X volume volume :=
    (measurePreserving_add_left (volume:Measure ℝ) l).quasiMeasurePreserving.comp
      ((volume:Measure ℝ).quasiMeasurePreserving_smul hw.ne')
  filter_upwards [yr,ae_restrict_of_ae (s:=Ioc (0:ℝ) 1) (mp.ae lk.ae_differentiableAt_real)] with y hy diff
  have E : deriv b =ᶠ[𝓝 (X y)] S :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds (maps y hy)) (fun x hx => sb (mem_Icc_of_Ioo hx))
  refine ⟨by change deriv b (X y)*w=w*S (X y); rw [E.eq_of_nhds,mul_comm],?_⟩
  change deriv (fun z => deriv b (X z)*w) y=w^2*deriv S (X y)
  rw [←E.deriv_eq]
  have H := ((diff.hasDerivAt.comp y (DX y)).mul_const w).deriv
  change deriv (fun z => deriv b (X z)*w) y=deriv (deriv b) (X y)*w*w at H
  rw [H]
  ring

end KS.Stability

