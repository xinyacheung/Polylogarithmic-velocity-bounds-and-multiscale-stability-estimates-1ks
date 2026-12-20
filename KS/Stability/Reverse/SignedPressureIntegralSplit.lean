import KS.Stability.Reverse.MaterialSliceIntegrable
import KS.Stability.Reverse.StoppedOpenFootIntegral
import KS.Stability.PhysicalSpace.ActualWeakJetMaterialSplit
import KS.Stability.PhysicalSpace.FlankFourthSpatialDerivative
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

private theorem weighted_bound {Y F : ℝ → ℝ} (y : MemLp Y 2 volume) (hm : Measurable F)
    {K : ℝ} (bound : ∀ x,Y x≠0 → |F x|≤K) :
    Integrable (fun x => F x*(Y x)^2) := by
  apply (y.integrable_sq.const_mul K).mono' (hm.aestronglyMeasurable.mul (y.aestronglyMeasurable.pow 2))
  apply Eventually.of_forall
  intro x
  change ‖F x*(Y x)^2‖≤K*(Y x)^2
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (Y x))]
  by_cases z : Y x=0
  · simp [z]
  · exact mul_le_mul_of_nonneg_right (bound x z) (sq_nonneg _)

private theorem wall_continuous_test {Y : ℝ → ℝ} {l w : ℝ} (y : MemLp Y 2 volume)
    (out : ∀ x,x∉Icc l (l+w) → Y x=0) {F : ℝ → ℝ} (h : Continuous F) :
    Integrable (fun x => F x*(Y x)^2) := by
  obtain ⟨K,b⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc l (l+w)) h.continuousOn
  exact weighted_bound y h.measurable (fun x hx => b x (by by_contra hn;exact hx (out x hn)))

set_option maxHeartbeats 260000 in
theorem reverse_signed_pressure_integral_split {n : ℕ} {φ : H1} {hφ}
    (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ) (t l w K : ℝ) (ht : 0<t)
    (htI : ∀ i,t∈Icc (j i).a (j i).b) (Y : ℝ → ℝ) (hY : MemLp Y 2 volume)
    (out : ∀ x,x∉Icc l (l+w) → Y x=0)
    (feet : ∀ x∈Icc l (l+w),∀ i,∃ pl pr,
      let u := x-(j i).speed*(t-(j i).epoch)
      ProtectedActualFootPast φ hφ pl t ((j i).finiteLeft t u+(j i).speed*(t-(j i).epoch)) K ∧
      ProtectedActualFootPast φ hφ pr t ((j i).finiteRight t u+(j i).speed*(t-(j i).epoch)) K) :
    let U := physicalKSHeightSlope φ hφ t
    let L := physicalKSHeightLinearTerm φ hφ t
    let F := fun x => ∑ i,(j i).θ/2*(j i).observedFootError 0 0 (t,x)
    let G := fun x => ∑ i,(j i).θ/2*((j i).observedGeometry 0 0 t x)
    let D := fun x => ∑ i,(j i).θ*(deriv ((j i).bareObservation 0 0 t) x)^2
    let S := fun x => physicalFiniteSignedWeakPressure j 0 0 (t,x)*(Y x)^2
    Integrable (fun x => F x*(Y x)^2) ∧ Integrable S ∧ (∫ x,S x)=(∫ x,deriv U x*(Y x)^2)/2-
      ((∑ i,(j i).θ)/2)*(∫ x,L x*(Y x)^2)+(∫ x,F x*(Y x)^2)-
      (∫ x,G x*(Y x)^2)-(∫ x,D x*(Y x)^2)/4 := by
  intro U L F G D S
  obtain ⟨C,_,cap⟩ := finite_actual_foot_source_bound
  have slice : Continuous (fun x : ℝ => (t,x)) := continuous_const.prodMk continuous_id
  have lc : Continuous L := by
    change Continuous ((fun p : ℝ × ℝ => physicalKSHeightLinearTerm φ hφ p.1 p.2) ∘ (fun x : ℝ => (t,x)))
    exact (physicalKSHeightLinearTerm_continuousOn_positive φ hφ).comp_continuous (f := fun x : ℝ => (t,x)) slice
      (fun x => ⟨ht,mem_univ _⟩)
  have uc : ContDiff ℝ 1 U := (physicalKSHeightSlope_space_contDiff_four φ hφ ht).of_le (by norm_num)
  have Iu := wall_continuous_test hY out (contDiff_one_iff_deriv.mp uc).2
  have Il := wall_continuous_test hY out lc
  have pair (i : Fin (n+1)) (x : ℝ) : (j i).observedFootError 0 0 (t,x)=
      (j i).ownFootError (t,x-(j i).speed*(t-(j i).epoch)) := by
    simp [PhysicalFiniteHeightLayer.observedFootError]
  have fm (i) : Measurable (fun x => (j i).observedFootError 0 0 (t,x)) := by
    simp_rw [pair]
    exact (reverse_actual_foot_measurable (j i)).comp
      (measurable_const.prodMk (measurable_id.sub measurable_const))
  have If : Integrable (fun x => F x*(Y x)^2) := by
    apply weighted_bound hY (Finset.measurable_sum (f := fun i x => (j i).θ/2*(j i).observedFootError 0 0 (t,x)) _ (fun i _ => measurable_const.mul (fm i)))
      (K := ∑ i,|(j i).θ/2| *(C*K^2))
    intro x h
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    obtain ⟨l₀,r₀,hp,hq⟩ := feet x (by by_contra h₀;exact h (out x h₀)) i
    rw [abs_mul,pair]
    exact mul_le_mul_of_nonneg_left (cap φ hφ (j i) t _ K l₀ r₀ hp hq) (abs_nonneg _)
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
  refine ⟨If,i₃.sub id,?_⟩
  rw [integral_sub i₃ id,integral_sub i₂ iG,integral_add i₁ If,integral_sub iu ie]
  dsimp only [u,e,d,f,ge]
  simp only [integral_const_mul]
  dsimp only [Θ]
  ring

end KS.Stability
