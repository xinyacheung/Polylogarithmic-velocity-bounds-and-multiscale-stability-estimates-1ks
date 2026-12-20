import KS.Stability.JointWalls.ProtectedMoment
import KS.Stability.Reverse.MaterialSliceIntegrable
import KS.Stability.PhysicalSpace.ActualWeakJetMaterialSplit
import KS.Stability.PhysicalSpace.FlankFourthSpatialDerivative
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
private theorem compact_wall_product {Y F : ℝ → ℝ} {l w : ℝ} (N : MemLp Y 2 volume)
    (out : ∀ x,x∉Ioo l (l+w) → Y x=0) (fm : Continuous F) : Integrable (fun x => F x*(Y x)^2) := by
  obtain ⟨R,H⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Icc l (l+w)) fm.continuousOn
  exact (joint_wall_protected_moment N fm.measurable out (fun x hx => H x (mem_Icc_of_Ioo hx))).1

set_option maxHeartbeats 800000 in
/-- All signed terms in the actual finite-layer pressure, after the only
foot input has been reduced to integrability of its actual weighted sum. -/
theorem joint_wall_pressure_split_of_integrable {n : ℕ} {φ : H1} {hφ}
    (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ) (t l w : ℝ) (ht : 0<t)
    (htI : ∀ i,t∈Icc (j i).a (j i).b) (Y : ℝ → ℝ)
    (hY : MemLp Y 2 volume) (out : ∀ x,x∉Ioo l (l+w) → Y x=0) :
    let U := physicalKSHeightSlope φ hφ t
    let L := physicalKSHeightLinearTerm φ hφ t
    let F := fun x => ∑ i,(j i).θ/2*(j i).observedFootError 0 0 (t,x)
    let G := fun x => ∑ i,(j i).θ/2*((j i).observedGeometry 0 0 t x)
    let D := fun x => ∑ i,(j i).θ*(deriv ((j i).bareObservation 0 0 t) x)^2
    let S := fun x => physicalFiniteSignedWeakPressure j 0 0 (t,x)*(Y x)^2
    Integrable (fun x => F x*(Y x)^2) → Integrable S ∧ (∫ x,S x)=(∫ x,deriv U x*(Y x)^2)/2-
      ((∑ i,(j i).θ)/2)*(∫ x,L x*(Y x)^2)+(∫ x,F x*(Y x)^2)-
      (∫ x,G x*(Y x)^2)-(∫ x,D x*(Y x)^2)/4 := by
  intro U L F G D S If
  have slice : Continuous (fun x : ℝ => (t,x)) := continuous_const.prodMk continuous_id
  have lc : Continuous L := by
    change Continuous ((fun p : ℝ × ℝ => physicalKSHeightLinearTerm φ hφ p.1 p.2) ∘ (fun x : ℝ => (t,x)))
    exact (physicalKSHeightLinearTerm_continuousOn_positive φ hφ).comp_continuous (f := fun x : ℝ => (t,x)) slice
      (fun x => ⟨ht,mem_univ _⟩)
  have uc : ContDiff ℝ 1 U := (physicalKSHeightSlope_space_contDiff_four φ hφ ht).of_le (by norm_num)
  have Iu := compact_wall_product hY out (contDiff_one_iff_deriv.mp uc).2
  have Il := compact_wall_product hY out lc
  obtain ⟨iG,_,iD⟩ := reverse_material_slice_integrable j t (Fin.last n) htI Y hY
  let Θ := ∑ i,(j i).θ
  let u := fun x => (2:ℝ)⁻¹*(deriv U x*(Y x)^2)
  let e := fun x => (Θ/2)*(L x*(Y x)^2)
  let f := fun x => F x*(Y x)^2
  let ge := fun x => G x*(Y x)^2
  let d := fun x => (4:ℝ)⁻¹*(D x*(Y x)^2)
  have iu : Integrable u := Iu.const_mul _
  have ie : Integrable e := Il.const_mul _
  have id : Integrable d := iD.const_mul _
  have E : S=fun x => u x-e x+f x-ge x-d x := by
    funext x
    have H := physicalFiniteSignedWeakPressure_split j 0 0 (t,x) (Y x)
    simp only [zero_mul,add_zero] at H
    have foot : (∑ i,(j i).θ*(j i).observedFootError 0 0 (t,x))/2=F x := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      ring
    change S x=(deriv U x/2-Θ*L x/2+(∑ i,(j i).θ*(j i).observedFootError 0 0 (t,x))/2-G x-D x/4)*(Y x)^2 at H
    rw [H,foot]
    dsimp only [u,e,f,ge,d]
    ring
  have i₁ : Integrable (fun x => u x-e x) := iu.sub ie
  have i₂ : Integrable (fun x => u x-e x+f x) := i₁.add If
  have i₃ : Integrable (fun x => u x-e x+f x-ge x) := i₂.sub iG
  rw [E]
  refine ⟨i₃.sub id,?_⟩
  rw [integral_sub i₃ id,integral_sub i₂ iG,integral_add i₁ If,integral_sub iu ie]
  dsimp only [u,e,d,f,ge]
  simp only [integral_const_mul]
  dsimp only [Θ]
  ring
end KS.Stability
