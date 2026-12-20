import KS.Stability.Clamped.ReverseAncestorShellBound
import KS.Stability.PhysicalSpace.ActualFiniteLayersClampedWeakForm

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators Topology
namespace KS.Stability

/-- The first weak product law already applies to the actual C¹ ancestor;
its Lipschitz first derivative need NOT have a continuous derivative. -/
theorem ancestor_exp_first_weak {p dp : CellL2}
    (H : CellZeroTraceDerivative p dp) (B A : C(ℝ,ℝ))
    (hB : ∀ x,HasDerivAt B (A x) x) :
    CellZeroTraceDerivative (ancestorExp B p)
      (ancestorExp B (ancestorFirst A p dp)) := by
  have h₁ : ∀ x,HasDerivAt (ancestorExpC B) ((ancestorExpC B*A) x) x := by
    intro x
    simpa only [ancestorExpC,ContinuousMap.coe_mk,ContinuousMap.mul_apply,mul_comm]
      using (hB x).exp
  have h := zero_trace_derivative_mul H (ancestorExpC B) (ancestorExpC B*A) h₁
  simpa only [ancestorExp,ancestorFirst,map_add,ancestor_exp_coeff_product] using h

/-- A COMMON physical coefficient for all six shell slots, extracted from
the actual finite observed layers on the full protected mother interval.
Only the coefficient is extended. Its local values and true slope are kept.
The Lipschitz constant is a qualification, NOT a new time-growth rate. -/
theorem actual_finite_ancestor_common_extension {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (p s₀ t c d : ℝ)
    (ht : 0<t) (hcd : c<d) (htI : ∀ i,t ∈ Icc (j i).a (j i).b)
    (hBuf : ∀ i x,x ∈ Icc c d →
      x+p*(t-s₀)-(j i).speed*(t-(j i).epoch) ∈
        Ioo ((j i).u+4*(j i).age*((j i).L : ℝ)) ((j i).v-4*(j i).age*((j i).L : ℝ))) :
    let b := fun x => ∑ i,(j i).observe p s₀ x t
    ∃ B : C(ℝ,ℝ),EqOn B b (Icc c d) ∧ Differentiable ℝ B ∧
      EqOn (deriv B) (deriv b) (Icc c d) ∧
      ∃ K : NNReal,LipschitzWith K (deriv B) := by
  intro b
  obtain ⟨hb,_,K,hL⟩ := physicalFiniteObservedLayers_local_weight j p s₀ t c d ht htI hBuf
  obtain ⟨B,hB,hBD,hBA,hBAL⟩ := affine_extension_of_local_spatial_weight hcd
    (fun x hx => (hb x hx).hasDerivAt) hL
  exact ⟨⟨B,hBD.continuous⟩,hB,hBD,hBA,K,hBAL⟩

/-- The first product law is classical under precisely C¹ regularity, while
the second product law holds a.e. for the actual Lipschitz ancestor slope.
The column's own a.e. second derivative remains an explicit qualification;
no C² assumption on B or continuity of A' is silently inserted. -/
theorem ancestor_weak_product_representatives {B P : ℝ → ℝ} {K : NNReal}
    (hB : Differentiable ℝ B) (hA : LipschitzWith K (deriv B))
    (hP : Differentiable ℝ P) (hP1 : ∀ᵐ x : ℝ,DifferentiableAt ℝ (deriv P) x)
    (σ : ℝ) :
    let F := fun x => Real.exp (σ*B x)*P x
    (∀ x,deriv F x=Real.exp (σ*B x)*(deriv P x+σ*deriv B x*P x)) ∧
    (∀ᵐ x : ℝ,deriv (deriv F) x=Real.exp (σ*B x)*
      (deriv (deriv P) x+σ^2*(deriv B x)^2*P x+
        σ*(2*deriv B x*deriv P x+deriv (deriv B) x*P x))) := by
  intro F
  refine ⟨?_,?_⟩
  · intro x
    exact (derivative_exp_weight_mul (s := σ) (hB x).hasDerivAt (hP x).hasDerivAt).deriv
  · filter_upwards [hA.ae_differentiableAt_real,hP1] with x hx hp
    exact (derivative2_exp_weight_mul σ x hB hP hx hp).deriv

end KS.Stability
