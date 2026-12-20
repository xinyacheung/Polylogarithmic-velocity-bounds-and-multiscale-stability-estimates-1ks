import KS.Stability.Reverse.JointFlankSpatialFamily
import KS.Stability.Reverse.ActualCellSlopeJets
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- On the exact clamped wall extend the sum of the actual finite
ancestor and the actual reciprocal log reference. Its true slope is
retained throughout the wall, including the two ends. -/
theorem reverse_joint_flank_wall_gauge {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
    (R : ℝ) (hR : 0<R) {K : ℝ} (hK : 0<K) {r₀ r₁ : ℝ}
    (h₀ : 0≤r₀) (h₁ : r₀<r₁) (hP : 0<1-3*r₁^4/20)
    (t l w : ℝ) (ht : 0<t) (hw : 0<w)
    (htI : ∀ i,t∈Icc (j i).a (j i).b)
    (buf : ∀ i x,x∈Icc l (l+w) → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
      Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ))) :
    let G := fun x => -(Real.log (physicalTwoFlankWeight φ hφ R hR K r₀ r₁ t x))/2
    let B := fun x => (∑ i,(j i).observe 0 0 x t)+G x
    let S := fun x => deriv (fun z => ∑ i,(j i).observe 0 0 z t) x+deriv G x
    ∃ b : C(ℝ,ℝ),EqOn b B (Icc l (l+w)) ∧ Differentiable ℝ b ∧
      EqOn (deriv b) S (Icc l (l+w)) ∧ ∃ k : ℝ≥0,LipschitzWith k (deriv b) := by
  intro G B S
  let J := reverse_joint_flank_log_jet φ hφ R hR hK h₀ h₁ hP ht (le_refl t) (le_add_of_nonneg_right hw.le : l≤l+w)
  have inside (x : ℝ) (hx : x∈Icc l (l+w)) : (t,x)∈Icc t t ×ˢ Icc l (l+w) := ⟨⟨le_rfl,le_rfl⟩,hx⟩
  have C : ContinuousOn (fun x => J.ddx t x) (Icc l (l+w)) :=
    J.cxx.comp ((continuous_const.prodMk continuous_id).continuousOn) (fun x hx => inside x hx)
  obtain ⟨kg,hkg⟩ := isCompact_Icc.exists_bound_of_continuousOn C
  have Lg : LipschitzOnWith kg.toNNReal (J.dx t) (Icc l (l+w)) :=
    (convex_Icc ..).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun x hx => (J.dd (t,x) (inside x hx)).hasDerivWithinAt)
      (fun x hx => by exact_mod_cast (hkg x hx).trans (Real.le_coe_toNNReal kg))
  obtain ⟨g,eg,dg,sg,lg⟩ := affine_extension_of_local_spatial_weight (F:=G) (lt_add_of_pos_right l hw)
    (fun x hx => J.d (t,x) (inside x hx)) Lg
  obtain ⟨b,eb,db,sb,k,lk⟩ := actual_finite_ancestor_common_extension j 0 0 t l (l+w)
    ht (lt_add_of_pos_right l hw) htI buf
  let Cb : C(ℝ,ℝ) := b+⟨g,dg.continuous⟩
  have D (x : ℝ) : HasDerivAt Cb (deriv b x+deriv g x) x := (db x).hasDerivAt.add (dg x).hasDerivAt
  have eqd : deriv Cb=(fun x => deriv b x+deriv g x) := funext fun x => (D x).deriv
  refine ⟨Cb,fun x hx => congrArg₂ (·+·) (eb hx) (eg hx),fun x => (D x).differentiableAt,?_,k+kg.toNNReal,?_⟩
  · intro x hx
    rw [eqd]
    exact congrArg₂ (·+·) (sb hx) ((sg hx).trans (J.d (t,x) (inside x hx)).deriv.symm)
  · rw [eqd]
    exact lk.add lg

end KS.Stability

