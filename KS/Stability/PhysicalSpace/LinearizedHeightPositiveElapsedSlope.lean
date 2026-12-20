import KS.Stability.PhysicalSpace.LinearizedHeightH3Tail

open Set Filter MeasureTheory
open scoped NNReal Topology

namespace KS.Stability

/-- All closed positive-tail H² lifts come from one continuous physical
slope on the entire punctured elapsed interval. Uniqueness is by the actual
H²-to-L² embedding; it is not assumed as extra trajectory regularity. -/
theorem IsPhysicalLinearizedHeight.exists_continuous_positive_elapsed_H2_slope
    (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) :
    let I := Ioc (0 : ℝ) (T : ℝ)
    let w : I → TimeInterval T := fun t => ⟨t,⟨t.property.1.le,t.property.2⟩⟩
    ∃ Z : C(I,H2), ∀ t, h2ToL2 (Z t) = h1D1 (P (w t)) := by
  dsimp only
  let I := Ioc (0 : ℝ) (T : ℝ)
  let w : I → TimeInterval T := fun t => ⟨t,⟨t.property.1.le,t.property.2⟩⟩
  have hex (t : I) : ∃ Z : H2, h2ToL2 Z = h1D1 (P (w t)) := by
    let δ : ℝ≥0 := ⟨(t : ℝ)/2,(half_pos t.property.1).le⟩
    have hδ : 0 < δ := half_pos t.property.1
    let x : Icc (δ : ℝ) (T : ℝ) := ⟨t,⟨(half_lt_self t.property.1).le,t.property.2⟩⟩
    obtain ⟨L,hL⟩ := hP.exists_H2_tail φ₀ hφ s T δ hδ P₀ P
    exact ⟨L x,hL x⟩
  choose Z hZ using hex
  have hCont : Continuous Z := by
    rw [continuous_iff_continuousAt]
    intro t
    let δ : ℝ≥0 := ⟨(t : ℝ)/2,(half_pos t.property.1).le⟩
    have hδ : 0 < δ := half_pos t.property.1
    have hδt : (δ : ℝ) < t := half_lt_self t.property.1
    have hδT : δ ≤ T := hδt.le.trans t.property.2
    obtain ⟨L,hL⟩ := hP.exists_H2_tail φ₀ hφ s T δ hδ P₀ P
    let proj : I → Icc (δ : ℝ) (T : ℝ) := fun r => Set.projIcc (δ : ℝ) (T : ℝ) hδT r
    have hp : Continuous proj := continuous_projIcc.comp continuous_subtype_val
    have heq : (fun r => L (proj r)) =ᶠ[𝓝 t] Z := by
      filter_upwards [continuous_subtype_val.continuousAt.eventually (lt_mem_nhds hδt)] with r hr
      have hmem : (r : ℝ) ∈ Icc (δ : ℝ) (T : ℝ) := ⟨hr.le,r.property.2⟩
      have hv : includeTimeIntervalFrom δ T (proj r) = w r := by
        apply Subtype.ext
        change ((proj r : Icc (δ : ℝ) (T : ℝ)) : ℝ) = (r : ℝ)
        exact congrArg (fun y : Icc (δ : ℝ) (T : ℝ) => (y : ℝ))
          (Set.projIcc_of_mem (a := (δ : ℝ)) (b := (T : ℝ)) hδT hmem)
      apply h2ToL2_injective
      exact ((hL (proj r)).trans (congrArg (fun q => h1D1 (P q)) hv)).trans (hZ r).symm
    exact ((L.continuous.comp hp).continuousAt).congr heq
  exact ⟨⟨Z,hCont⟩,hZ⟩


end KS.Stability
