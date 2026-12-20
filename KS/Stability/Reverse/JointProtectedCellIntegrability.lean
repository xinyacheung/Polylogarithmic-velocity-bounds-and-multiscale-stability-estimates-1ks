import KS.Stability.Reverse.JointLocalDensityIntegrable
import KS.Stability.Reverse.JointActualLayerMoments
import KS.Stability.Reverse.ActualCellWeight
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- All signed and mixed terms on the actual protected clamped column are
integrable across its walls after cancellation of the ancestor source. -/
theorem reverse_joint_protected_cell_integrability {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) {t l w : ℝ} (ht : 0<t) (hw : 0<w)
    (htI : ∀ i,t∈Icc (j i).a (j i).b) (hθ : ∀ i,0≤(j i).θ)
    (buf : ∀ i x,x∈Icc l (l+w) → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
      Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ)))
    (Y b q : ℝ → ℝ) (cy : ContDiff ℝ 1 Y) (cb : ContDiff ℝ 2 b) (cq : Continuous q)
    (off : ∀ x,x∉Ioo l (l+w) → Y x=0 ∧ deriv Y x=0) (v z : ℝ)
    (iq : IntervalIntegrable (fun x => (deriv (deriv Y) x)^2) volume v z) :
    let a := deriv b
    let A := deriv (fun x => ∑ i,(j i).observe 0 0 x t)
    let S := fun x => A x+a x
    let Δ := fun x => ∑ i,(j i).θ*(deriv ((j i).bareObservation 0 0 t) x)^2
    IntervalIntegrable (fun x => jointSpatialDensity (S x) (deriv S x) (q x) (Y x) (deriv Y x) (deriv (deriv Y) x)) volume v z ∧
    IntervalIntegrable (fun x => (A x*deriv Y x)^2) volume v z ∧
    IntervalIntegrable (fun x => (deriv A x*Y x)^2) volume v z ∧
    IntervalIntegrable (fun x => Δ x*(Y x)^2) volume v z := by
  intro a A S Δ
  obtain ⟨fb,_,_,same,k,hk⟩ := actual_finite_ancestor_common_extension j 0 0 t l (l+w) ht (lt_add_of_pos_right _ hw) htI buf
  let A' := deriv fb
  have eqA (x : ℝ) (hx : x∈Ioo l (l+w)) : A'=ᶠ[𝓝 x] A :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) (fun y hy => same (mem_Icc_of_Ioo hy))
  let C := fun x => A' x+a x
  have ca := cb.differentiable_deriv_two.continuous
  have cC : Continuous C := hk.continuous.add ca
  have da := cb.deriv'.continuous_deriv_one
  obtain ⟨B,hB⟩ := isCompact_uIcc.exists_bound_of_continuousOn (s:=uIcc v z) da.continuousOn
  have bnd : ∀ᵐ x ∂volume.restrict (uIoc v z),|deriv C x|≤(k:ℝ)+B := by
    filter_upwards [ae_restrict_of_ae (s:=uIoc v z) hk.ae_differentiableAt_real,ae_restrict_mem measurableSet_Ioc] with x dx mem
    rw [show deriv C x=deriv A' x+deriv a x from (dx.hasDerivAt.fun_add (cb.differentiable_deriv_two x).hasDerivAt).deriv]
    apply (abs_add_le _ _).trans
    apply add_le_add
    · exact norm_deriv_le_of_lipschitz hk
    · exact hB x (mem_Icc_of_Ioc mem)
  have g := reverse_joint_local_density_integrable C q Y v z cC cq cy iq _ bnd
  have eqC (x : ℝ) (hx : x∈Ioo l (l+w)) : C=ᶠ[𝓝 x] S := (eqA x hx).fun_add (Filter.EventuallyEq.rfl (f:=a))
  have raw : IntervalIntegrable (fun x => (deriv A' x*Y x)^2) volume v z := by
    have I := ((cy.continuous.pow 2).intervalIntegrable (μ:=volume) v z).const_mul ((k:ℝ)^2)
    apply I.mono_fun' ((((measurable_deriv A').mul cy.continuous.measurable).pow_const 2).aestronglyMeasurable)
    filter_upwards with x
    change ‖(deriv A' x*Y x)^2‖≤(k:ℝ)^2*(Y x)^2
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow]
    simpa only [sq_abs] using mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (show |deriv A' x|≤(k:ℝ) from norm_deriv_le_of_lipschitz hk) 2) (sq_nonneg (Y x))
  have gd : IntervalIntegrable (fun x => Δ x*(Y x)^2) volume v z := by
    let D₀ := ∑ i,(j i).θ*(2*((j i).L:ℝ))^2
    have md : Measurable Δ := Finset.measurable_sum _ (fun i _ => measurable_const.mul ((measurable_deriv _).pow_const 2))
    have dp (x : ℝ) : 0≤Δ x := Finset.sum_nonneg (fun i _ => mul_nonneg (hθ i) (sq_nonneg _))
    apply (((cy.continuous.pow 2).intervalIntegrable (μ:=volume) v z).const_mul D₀).mono_fun' (md.mul (cy.continuous.measurable.pow_const 2)).aestronglyMeasurable
    filter_upwards with x
    change ‖Δ x*(Y x)^2‖≤D₀*(Y x)^2
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (dp x) (sq_nonneg _))]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ((j i).bareObservation_deriv_bound 0 0 t x) 2) (hθ i))
  refine ⟨g.congr_uIoo ?_,((hk.continuous.mul cy.continuous_deriv_one).pow 2).intervalIntegrable v z |>.congr_uIoo ?_,
    raw.congr_uIoo ?_,gd⟩ <;> intro x _
  · by_cases h : x∈Ioo l (l+w)
    · change jointSpatialDensity (C x) (deriv C x) _ _ _ _= _
      rw [(eqC x h).deriv_eq,(eqC x h).eq_of_nhds]
    · simp [jointSpatialDensity,(off x h).1,(off x h).2]
  · by_cases h : x∈Ioo l (l+w)
    · change (A' x*deriv Y x)^2=_; rw [(eqA x h).eq_of_nhds]
    · simp [(off x h).2]
  · by_cases h : x∈Ioo l (l+w)
    · change (deriv A' x*Y x)^2=_; rw [(eqA x h).deriv_eq]
    · simp [(off x h).1]
end KS.Stability
