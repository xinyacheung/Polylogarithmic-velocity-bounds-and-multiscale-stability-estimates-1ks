import KS.Stability.Reverse.ActualCellWeight
import KS.Stability.Reverse.PhysicalJetPullback
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem reverse_actual_cell_slope_jets {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (t l w : ℝ) (ht : 0<t) (hw : 0<w)
    (htI : ∀ i,t∈Icc (j i).a (j i).b)
    (buf : ∀ i x,x∈Icc l (l+w) → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
      Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ)))
    (B A : C(ℝ,ℝ)) (hB : ∀ y,HasDerivAt B (A y) y)
    (hb : ∀ y∈Icc (0:ℝ) 1,B y=∑ i,(j i).observe 0 0 (l+w*y) t) :
    let S := deriv (fun x => ∑ i,(j i).observe 0 0 x t)
    ∀ᵐ y ∂cellMeasure,A y=w*S (l+w*y) ∧ deriv (A:ℝ → ℝ) y=w^2*deriv S (l+w*y) := by
  intro S
  obtain ⟨b,be,bd,se,K,sL⟩ := actual_finite_ancestor_common_extension j 0 0 t l (l+w)
    ht (lt_add_of_pos_right _ hw) htI buf
  let X := fun y : ℝ => l+w*y
  have DX (y : ℝ) : HasDerivAt X w y := by
    simpa only [X,id_eq,mul_one] using ((hasDerivAt_id y).const_mul w).const_add l
  have maps (y : ℝ) (hy : y∈Ioo (0:ℝ) 1) : X y∈Ioo l (l+w) :=
    ⟨by dsimp only [X];linarith [mul_pos hw hy.1],by dsimp only [X];linarith [mul_lt_mul_of_pos_left hy.2 hw]⟩
  have Bsame (y : ℝ) (hy : y∈Ioo (0:ℝ) 1) : B =ᶠ[𝓝 y] fun x => b (X x) :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hy) (fun x hx =>
      (hb x (mem_Icc_of_Ioo hx)).trans (be (mem_Icc_of_Ioo (maps x hx))).symm)
  have Dsame (y : ℝ) (hy : y∈Ioo (0:ℝ) 1) : A y=w*deriv b (X y) := by
    calc A y = deriv (B:ℝ → ℝ) y := (hB y).deriv.symm
         _ = _ := (Bsame y hy).deriv_eq
         _ = deriv b (X y)*w := ((bd (X y)).hasDerivAt.comp y (DX y)).deriv
         _ = _ := mul_comm _ _
  have yr : ∀ᵐ y ∂cellMeasure,y∈Ioo (0:ℝ) 1 := by
    change ∀ᵐ y ∂(volume.restrict (Ioc (0:ℝ) 1)),_
    rw [←restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have mp : QuasiMeasurePreserving X volume volume :=
    (measurePreserving_add_left (volume:Measure ℝ) l).quasiMeasurePreserving.comp
      ((volume:Measure ℝ).quasiMeasurePreserving_smul hw.ne')
  filter_upwards [yr,ae_restrict_of_ae (s := Ioc (0:ℝ) 1) (mp.ae sL.ae_differentiableAt_real)] with y hy diff
  have e : deriv (b:ℝ → ℝ) =ᶠ[𝓝 (X y)] S :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds (maps y hy)) (fun x hx => se (mem_Icc_of_Ioo hx))
  have a : (A:ℝ → ℝ) =ᶠ[𝓝 y] (fun u => w*deriv b (X u)) :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hy) (fun x hx => Dsame x hx)
  refine ⟨(Dsame y hy).trans (congrArg (w*·) e.eq_of_nhds),?_⟩
  change deriv (A:ℝ → ℝ) y=w^2*deriv S (X y)
  rw [a.deriv_eq,←e.deriv_eq]
  have h := ((diff.hasDerivAt.comp y (DX y)).const_mul w).deriv
  change deriv (fun z => w*deriv b (X z)) y=w*(deriv (deriv b) (X y)*w) at h
  rw [h];ring
end KS.Stability
