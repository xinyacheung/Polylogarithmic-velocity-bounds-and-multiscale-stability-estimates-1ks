import KS.Stability.Reverse.MaterialSliceIntegrable
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem reverse_geometry_reserves {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (i₀ : Fin n) (t : ℝ)
    (ht : ∀ i,t∈Icc (j i).a (j i).b) (hθ : ∀ i,0≤(j i).θ)
    (Y : ℝ → ℝ) (N : MemLp Y 2 volume) :
    let G := fun x => ∑ i,(j i).θ/2*((j i).observedGeometry 0 0 t x)
    let G₀ := fun x => (j i₀).θ/2*((j i₀).observedGeometry 0 0 t x)
    let Δ := fun x => ∑ i,(j i).θ*(deriv ((j i).bareObservation 0 0 t) x)^2
    0≤(∫ x,G x*(Y x)^2)-(∫ x,G₀ x*(Y x)^2) ∧ 0≤∫ x,Δ x*(Y x)^2 := by
  intro G G₀ Δ
  have rad (f : ℝ × ℝ → ℝ) (d : ℝ) (x : ℝ × ℝ) : 0≤gapRayLength f d x :=
    Real.sSup_nonneg' ⟨0,Or.inl rfl,le_refl 0⟩
  have geo (i : Fin n) (x : ℝ) : 0≤(j i).observedGeometry 0 0 t x := by
    unfold PhysicalFiniteHeightLayer.observedGeometry finiteClippedEnvelopeGeometry
    exact div_nonneg (mul_nonneg (rad _ _ _) (rad _ _ _)) (by positivity)
  have ⟨iG,i₀G,_⟩ := reverse_material_slice_integrable j t i₀ ht Y N
  constructor
  · apply sub_nonneg.mpr (integral_mono i₀G iG _)
    intro x
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact Finset.single_le_sum (f := fun i => (j i).θ/2*((j i).observedGeometry 0 0 t x))
      (fun i _ => mul_nonneg (div_nonneg (hθ i) (by norm_num)) (geo i x)) (Finset.mem_univ i₀)
  · apply integral_nonneg
    intro x
    exact mul_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (hθ i) (sq_nonneg _))) (sq_nonneg _)
end KS.Stability
