import KS.Stability.Estimates.ConjugatedActualSlice
import KS.Stability.Estimates.ConjugatedWeightBounds

open Set Filter MeasureTheory
open scoped NNReal ENNReal BigOperators

namespace KS.Stability

/-- All slice regularity and integrability used in whole-line coercivity
and pressure follow for the same finite-weight conjugate of the true tangent. -/
theorem conjugated_actual_regularity {k : ℕ} (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (h θ : Fin k → ℝ)
    (hh : ∀ j, 0 < h j) {t : ℝ} (ht : 0 < t)
    (P : H1) (Z : H2) (hZ : h2ToL2 Z = h1D1 P) :
    let B := fun x => ∑ j, physicalKSHeightWeight φ hφ (h j) (θ j) t x
    let A := deriv B
    let Y := fun x => Real.exp (-B x)*(h1Representative P x).re
    Differentiable ℝ Y ∧ (∀ᵐ x ∂volume, DifferentiableAt ℝ (deriv Y) x) ∧
    (∀ a c, AbsolutelyContinuousOnInterval Y a c) ∧
    (∀ a c, AbsolutelyContinuousOnInterval (deriv Y) a c) ∧
    MemLp Y 2 volume ∧ MemLp (deriv Y) 2 volume ∧ MemLp (deriv (deriv Y)) 2 volume ∧
    MemLp (fun x => A x^2*Y x) 2 volume ∧ MemLp (fun x => deriv A x*Y x) 2 volume ∧
    MemLp (fun x => A x*deriv Y x) 2 volume ∧ MemLp (fun x => A x*Y x) 2 volume := by
  let B := fun x => ∑ j, physicalKSHeightWeight φ hφ (h j) (θ j) t x
  let A := deriv B
  let W := fun x => (h1Representative P x).re
  let E := fun x => Real.exp (-B x)
  let Y := fun x => E x * W x
  obtain ⟨hb,_,K,hK⟩ := physicalKSLayerWeight_spatial φ hφ h θ hh ht
  obtain ⟨hE,hA,hDA⟩ := layer_weight_multipliers φ hφ h θ hh ht
  obtain ⟨hW,_,_,hw₀,hw₁,hw₂⟩ := actual_slice P Z hZ
  have hw : Differentiable ℝ W := hW.differentiable (by decide)
  have hdw : Differentiable ℝ (deriv W) := (show ContDiff ℝ 1 (deriv W) from hW.deriv').differentiable (by decide)
  have hY : Differentiable ℝ Y := ((hb.neg).exp).mul hw
  have h1 : deriv Y = fun x => E x*(deriv W x-A x*W x) := by
    funext x
    simpa only [Y,E,A,neg_one_mul,neg_mul,one_mul,← sub_eq_add_neg] using
      (derivative_exp_weight_mul (s := -1) (hb x).hasDerivAt (hw x).hasDerivAt).deriv
  have h2 := fun x (hx : DifferentiableAt ℝ A x) =>
    derivative2_exp_weight_mul (-1) x hb hw hx (hdw x)
  have hac (a c : ℝ) := exp_weight_mul_absolutelyContinuous hb hK hW (-1) a c
  have hAY : MemLp (fun x => A x*W x) 2 volume := hA.fun_mul hw₀
  have hY₀ : MemLp Y 2 volume := hE.fun_mul hw₀
  have hY₁ : MemLp (deriv Y) 2 volume := by
    rw [h1]; exact hE.fun_mul (hw₁.sub hAY)
  have hA2 : MemLp (fun x => A x^2) ∞ volume := by simpa only [sq] using hA.fun_mul hA
  refine ⟨hY,?_,fun a c => ?_,fun a c => ?_,hY₀,hY₁,?_,hA2.fun_mul hY₀,hDA.fun_mul hY₀,
    hA.fun_mul hY₁,hA.fun_mul hY₀⟩
  · filter_upwards [hK.ae_differentiableAt_real] with x hx
    simpa only [Y,E,neg_one_mul] using (h2 x hx).differentiableAt
  · simpa only [Y,E,neg_one_mul] using (hac a c).1
  · simpa only [Y,E,neg_one_mul] using (hac a c).2
  · have hm : MemLp (fun x => E x*(deriv (deriv W) x+A x^2*W x-
        (2*A x*deriv W x+deriv A x*W x))) 2 volume :=
      hE.fun_mul ((hw₂.add (hA2.fun_mul hw₀)).sub (((hA.const_mul 2).fun_mul hw₁).add (hDA.fun_mul hw₀)))
    apply hm.ae_eq
    filter_upwards [hK.ae_differentiableAt_real] with x hx
    simpa only [Y,E,A,neg_one_mul,neg_sq,one_pow,one_mul,← sub_eq_add_neg] using (h2 x hx).deriv.symm

end KS.Stability
