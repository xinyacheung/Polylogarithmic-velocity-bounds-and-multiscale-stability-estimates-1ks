import KS.Stability.PhysicalSpace.ActualFiniteAncestorSpatial

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators

namespace KS.Stability

/-- All slope terms belong to one physical finite potential. Each
inherited observation is taken inside its own true protected buffer. -/
theorem physicalFiniteObservedLayers_local_weight {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (p s₀ t c d : ℝ)
    (ht : 0 < t) (htI : ∀ i, t ∈ Icc (j i).a (j i).b)
    (hBuf : ∀ i x, x ∈ Icc c d →
      x+p*(t-s₀)-(j i).speed*(t-(j i).epoch) ∈
        Ioo ((j i).u+4*(j i).age*((j i).L : ℝ)) ((j i).v-4*(j i).age*((j i).L : ℝ))) :
    let B := fun x => ∑ i, (j i).observe p s₀ x t
    (∀ x ∈ Icc c d, DifferentiableAt ℝ B x) ∧
      (∀ x ∈ Icc c d, deriv B x = ∑ i, deriv (fun y => (j i).observe p s₀ y t) x) ∧
      ∃ L : NNReal, LipschitzOnWith L (deriv B) (Icc c d) := by
  dsimp only
  let f := fun i x => (j i).observe p s₀ x t
  let B := fun x => ∑ i,f i x
  have H (i : Fin n) := (j i).observe_local_spatial p s₀ t c d ht (htI i) (hBuf i)
  choose hd hL using H
  choose L hL' using hL
  have hD (x : ℝ) (hx : x ∈ Icc c d) : HasDerivAt B (∑ i,deriv (f i) x) x :=
    HasDerivAt.fun_sum fun i _ => (hd i x hx).hasDerivAt
  refine ⟨fun x hx => (hD x hx).differentiableAt,fun x hx => (hD x hx).deriv,∑ i,L i,?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.dist_eq,Real.dist_eq,(hD x hx).deriv,(hD y hy).deriv,←Finset.sum_sub_distrib,
    NNReal.coe_sum,Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
    simpa only [Real.dist_eq] using (hL' i).dist_le_mul x hx y hy)


end KS.Stability
