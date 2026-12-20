import KS.Stability.PhysicalSpace.ActualFiniteMaterialAbsorption
import KS.Stability.Reverse.JointIMSError
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem reverse_joint_actual_layer_moments {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) {t l w : ℝ} (ht : 0<t)
    (htI : ∀ i,t∈Icc (j i).a (j i).b) (hθ : ∀ i,0≤(j i).θ)
    (hBuf : ∀ i y,y∈Icc l (l+w) → y+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
      Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ))) :
    let A := deriv (fun x => ∑ i,(j i).observe 0 0 x t)
    let Δ := fun x => ∑ i,(j i).θ*(deriv ((j i).bareObservation 0 0 t) x)^2
    let Θ := ∑ i,(j i).θ
    let Λ := ∑ i,(j i).θ*((j i).L:ℝ)^(2/3:ℝ)
    ∀ x∈Icc l (l+w),A x^4≤Λ^3*Δ x/4 ∧ A x^2≤(Θ/4)*Δ x := by
  intro A Δ Θ Λ x hx
  have K := layeredMaterial_bounds Finset.univ (fun i => (j i).θ)
    (fun i => deriv ((j i).bareObservation 0 0 t) x) (fun i => ((j i).L:ℝ)) (C := 2)
    (fun i _ => hθ i) (fun i _ => (j i).L.coe_nonneg) (fun i _ => (j i).bareObservation_deriv_bound 0 0 t x)
  have S := physicalFiniteObservedLayers_material_slope j 0 0 t l (l+w) x ht htI hBuf hx
  change A x=_ at S
  rw [←S] at K
  change A x^4≤2^2*Λ^3*Δ x/16 ∧ A x^2≤Θ*Δ x/4 at K
  constructor <;> linarith only [K.1,K.2]
end KS.Stability
