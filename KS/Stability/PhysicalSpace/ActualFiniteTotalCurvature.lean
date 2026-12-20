import KS.Stability.PhysicalSpace.ActualFiniteAncestorCurvature

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators Topology

namespace KS.Stability

/-- All active finite-layer curvatures on the receiving slice use the
same physical q evaluated at the same moving position. -/
theorem physicalFiniteObservedLayers_total_curvature_ae {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (p s₀ t c d : ℝ)
    (ht : 0 < t) (hcd : c ≤ d) (htI : ∀ i, t ∈ Icc (j i).a (j i).b)
    (hBuf : ∀ i x, x ∈ Icc c d →
      x+p*(t-s₀)-(j i).speed*(t-(j i).epoch) ∈
        Ioo ((j i).u+4*(j i).age*((j i).L : ℝ)) ((j i).v-4*(j i).age*((j i).L : ℝ)))
    (hθ : ∀ i, 0 ≤ (j i).θ) :
    let B := fun x => ∑ i,(j i).observe p s₀ x t
    let q := fun x => deriv (physicalKSHeightSlope φ hφ t) (x+p*(t-s₀))
    let Θ := ∑ i,(j i).θ
    let Λh := ∑ i,(j i).θ/(j i).age
    ∀ᵐ x : ℝ, x ∈ Ioo c d →
      deriv (deriv B) x =
        ∑ i,(j i).θ/2*(if 0 < (j i).bareObservation p s₀ t x then q x+1/(j i).age else 0) ∧
      (deriv (deriv B) x)^2 ≤ ((Θ*|q x|+Λh)/2)^2 := by
  dsimp only
  let f := fun i x => (j i).observe p s₀ x t
  let B := fun x => ∑ i,f i x
  let q := fun x => deriv (physicalKSHeightSlope φ hφ t) (x+p*(t-s₀))
  let J := fun i x => (j i).θ/2*(if 0 < (j i).bareObservation p s₀ t x then q x+1/(j i).age else 0)
  obtain ⟨_,hB,_,_⟩ := physicalFiniteObservedLayers_local_weight j p s₀ t c d ht htI hBuf
  have H (i : Fin n) := (j i).observe_local_spatial p s₀ t c d ht (htI i) (hBuf i)
  choose hD₀ hK using H
  choose K hKL using hK
  have hDer := ae_all_iff.mpr (fun i : Fin n => (hKL i).ae_differentiableWithinAt_of_mem_real)
  have hPart := ae_all_iff.mpr (fun i : Fin n => (j i).observe_curvature_ae p s₀ t c d ht hcd (htI i) (hBuf i))
  filter_upwards [hDer,hPart] with x hx hPartx hxi
  have hN : ∀ᶠ y in 𝓝 x, y ∈ Ioo c d := Ioo_mem_nhds hxi.1 hxi.2
  have hxI : x ∈ Icc c d := ⟨hxi.1.le,hxi.2.le⟩
  have hE : deriv B =ᶠ[𝓝 x] fun y => ∑ i,deriv (f i) y :=
    hN.mono fun y hy => hB y ⟨hy.1.le,hy.2.le⟩
  have hD (i : Fin n) : HasDerivAt (deriv (f i)) (J i x) x := by
    have H := (hx i hxI).differentiableAt (Icc_mem_nhds hxi.1 hxi.2)
    exact H.hasDerivAt.congr_deriv (hPartx i hxi)
  have hEq : deriv (deriv B) x = ∑ i,J i x :=
    (((HasDerivAt.fun_sum fun i _ => hD i).congr_of_eventuallyEq hE).deriv)
  refine ⟨hEq,?_⟩
  rw [hEq,←sq_abs (∑ i,J i x)]
  apply pow_le_pow_left₀ (abs_nonneg _) _ 2
  have hJ (i : Fin n) : |J i x| ≤ ((j i).θ*|q x|+(j i).θ/(j i).age)/2 := by
    have hAge := (j i).hAge
    dsimp only [J]
    by_cases h : 0 < (j i).bareObservation p s₀ t x
    · rw [ite_eq_left h,abs_mul,abs_of_nonneg (div_nonneg (hθ i) (by norm_num))]
      refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (div_nonneg (hθ i) (by norm_num))).trans_eq ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ 1/(j i).age)]
      ring
    · rw [ite_eq_right h,mul_zero,abs_zero]
      exact div_nonneg (add_nonneg (mul_nonneg (hθ i) (abs_nonneg _))
        (div_nonneg (hθ i) hAge.le)) (by norm_num)
  calc
    _ ≤ ∑ i,|J i x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i,((j i).θ*|q x|+(j i).θ/(j i).age)/2 := Finset.sum_le_sum (fun i _ => hJ i)
    _ = _ := by
      simp only [q,div_eq_mul_inv,←Finset.sum_mul,Finset.sum_add_distrib]


end KS.Stability
