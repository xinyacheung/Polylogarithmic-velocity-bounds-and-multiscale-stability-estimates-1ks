import KS.Stability.Clamped.ReverseFiniteAncestorSpatial

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators Topology
namespace KS.Stability

/-- A single spatial slope modulus for the entire protected time rectangle.
All layers are evaluated on their own physical buffers throughout this rectangle. -/
theorem finite_ancestor_rectangle_spatial {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (p s₀ a b c d : ℝ)
    (ha : 0<a) (hab : a≤b)
    (htI : ∀ i t,t∈Icc a b → t∈Icc (j i).a (j i).b)
    (hBuf : ∀ i t,t∈Icc a b → ∀ x∈Icc c d,
      x+p*(t-s₀)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ))
          ((j i).v-4*(j i).age*((j i).L:ℝ))) :
    ∃ C : NNReal,∀ t∈Icc a b,
      (∀ x∈Icc c d,DifferentiableAt ℝ (fun y => ∑ i,(j i).observe p s₀ y t) x) ∧
      LipschitzOnWith C (deriv (fun y => ∑ i,(j i).observe p s₀ y t)) (Icc c d) := by
  obtain ⟨K,hK⟩ := physicalKSHeightSlope_uniform_lipschitz φ hφ ha hab
  let C (i : Fin n) : NNReal :=
    ⟨|(j i).θ/2| * ((K:ℝ)+max (K:ℝ) (j i).age⁻¹),by positivity⟩
  refine ⟨∑ i,C i,?_⟩
  intro t ht
  have H (i : Fin n) := observed_layer_spatial_with_cap (j i) p s₀ t c d
    (ha.trans_le ht.1) (htI i t ht) K (hK t ht) (hBuf i t ht)
  have hd (x : ℝ) (hx : x∈Icc c d) :
      HasDerivAt (fun y => ∑ i,(j i).observe p s₀ y t)
        (∑ i,deriv (fun y => (j i).observe p s₀ y t) x) x :=
    HasDerivAt.fun_sum fun i _ => ((H i).1 x hx).hasDerivAt
  refine ⟨fun x hx => (hd x hx).differentiableAt,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  rw [Real.dist_eq,Real.dist_eq,(hd x hx).deriv,(hd y hy).deriv,
    ←Finset.sum_sub_distrib,NNReal.coe_sum,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  simpa only [Real.dist_eq] using (H i).2.dist_le_mul x hx y hy

/-- The actual spatial derivative is jointly continuous on the OPEN
protected rectangle; no time derivative of that slope is asserted. -/
theorem finite_ancestor_rectangle_slope_continuous {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (p s₀ a b c d : ℝ)
    (ha : 0<a) (hab : a≤b)
    (htI : ∀ i t,t∈Icc a b → t∈Icc (j i).a (j i).b)
    (hBuf : ∀ i t,t∈Icc a b → ∀ x∈Icc c d,
      x+p*(t-s₀)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ))
          ((j i).v-4*(j i).age*((j i).L:ℝ))) :
    ContinuousOn (fun z : ℝ × ℝ => deriv (fun x => ∑ i,(j i).observe p s₀ x z.1) z.2)
      (Ioo a b ×ˢ Ioo c d) := by
  obtain ⟨K,hK⟩ := finite_ancestor_rectangle_spatial j p s₀ a b c d ha hab htI hBuf
  have hc : Continuous (fun z : ℝ × ℝ => ∑ i,(j i).observe p s₀ z.2 z.1) :=
    continuous_finsetSum _ (fun i _ => (j i).observe_joint_continuous p s₀)
  intro z hz
  apply ContinuousAt.continuousWithinAt
  exact continuousAt_buffered_spatial_slope (F := fun t x => ∑ i,(j i).observe p s₀ x t)
    (D := fun t x => deriv (fun y => ∑ i,(j i).observe p s₀ y t) x) K.coe_nonneg hz.1 hz.2 hc
    (fun t ht x hx => ((hK t ⟨ht.1.le,ht.2.le⟩).1 x ⟨hx.1.le,hx.2.le⟩).hasDerivAt)
    (fun t ht x hx y hy => by
      simpa only [Real.dist_eq] using (hK t ⟨ht.1.le,ht.2.le⟩).2.dist_le_mul
        x ⟨hx.1.le,hx.2.le⟩ y ⟨hy.1.le,hy.2.le⟩)

/-- The genuine weak second derivative exists almost everywhere on each
spatial slice, and its total-derivative representative is bounded everywhere
inside. This is H2 qualification, not continuity of the second derivative. -/
theorem finite_ancestor_rectangle_second_slices {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (p s₀ a b c d : ℝ)
    (ha : 0<a) (hab : a≤b)
    (htI : ∀ i t,t∈Icc a b → t∈Icc (j i).a (j i).b)
    (hBuf : ∀ i t,t∈Icc a b → ∀ x∈Icc c d,
      x+p*(t-s₀)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ))
          ((j i).v-4*(j i).age*((j i).L:ℝ))) :
    ∃ C : NNReal,∀ t∈Icc a b,
      (∀ᵐ x ∂(volume:Measure ℝ),x∈Ioo c d →
        DifferentiableAt ℝ (deriv (fun y => ∑ i,(j i).observe p s₀ y t)) x) ∧
      ∀ x∈Ioo c d,|deriv (deriv (fun y => ∑ i,(j i).observe p s₀ y t)) x|≤C := by
  obtain ⟨K,hK⟩ := finite_ancestor_rectangle_spatial j p s₀ a b c d ha hab htI hBuf
  refine ⟨K,fun t ht => ⟨?_,?_⟩⟩
  · filter_upwards [(hK t ht).2.ae_differentiableWithinAt_of_mem_real] with x hx
    intro hxi
    exact (hx ⟨hxi.1.le,hxi.2.le⟩).differentiableAt (Icc_mem_nhds hxi.1 hxi.2)
  · intro x hx
    simpa only [Real.norm_eq_abs] using
      norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hx.1 hx.2) (hK t ht).2

end KS.Stability
