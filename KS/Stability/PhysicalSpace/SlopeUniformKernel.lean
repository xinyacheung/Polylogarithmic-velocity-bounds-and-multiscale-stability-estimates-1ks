import KS.Stability.PhysicalSpace.SlopeDerivativeApprox
import KS.Stability.PhysicalSpace.SlopeEndpointLimit

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal
namespace KS.Stability

/-- A compact L² family admits a single square bound for all sufficiently
fine normalized kernels, including every trajectory time. -/
theorem small_kernel_test_bound {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
    (F : C(ι,L2)) :
    ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ (ρ : Schwartz) (ε : ℝ), ε < δ →
      (∀ r, 0 ≤ (ρ r).re) → (∀ r, (ρ r).im = 0) → (∫ r, (ρ r).re) = 1 →
      (∀ r, ε < |r| → (ρ r).re = 0) → ∀ t,
      let V := fun x => (schwartzTestL2 (centeredLinearizedHeightKernel ρ x) (F t)).re
      (∫ x, (V x)^2) ≤ B := by
  obtain ⟨δ,hδ,H⟩ := compact_centered_tests F (show (0:ℝ)<1 by norm_num)
  refine ⟨2+2*‖F‖^2,δ,by positivity,hδ,?_⟩
  intro ρ ε hε hp hr hm hs t V
  let g := fun x => (F t x).re
  let D := fun x => V x-g x
  have he := H ρ ε hε hp hr hm hs t
  have hg := (Complex.reCLM.comp_memLp (F t)).integrable_sq
  have hg₂ : (∫ x,(g x)^2) ≤ ‖F‖^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm F t) 2)
    rw [l2_norm_sq_eq_integral]
    apply integral_mono hg (Lp.memLp (F t)).norm.integrable_sq
    intro x
    change (g x)^2 ≤ ‖F t x‖^2
    rw [← sq_abs (g x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  have hb (x : ℝ) : (V x)^2 ≤ 2*(D x)^2+2*(g x)^2 := by
    dsimp only [D]; nlinarith only [sq_nonneg (V x-2*g x)]
  have he' : Integrable (fun x => (D x)^2) volume := he.1
  have hg' : Integrable (fun x => (g x)^2) volume := hg
  have hi := integral_mono_of_nonneg (.of_forall fun x => sq_nonneg (V x))
    ((he'.const_mul 2).add (hg'.const_mul 2)) (.of_forall hb)
  change (∫ x,(V x)^2) ≤ ∫ x, 2*(D x)^2+2*(g x)^2 at hi
  rw [integral_add (he'.const_mul 2) (hg'.const_mul 2),integral_const_mul,integral_const_mul] at hi
  have hD : (∫ x,(D x)^2) ≤ (1:ℝ)^2 := he.2
  linarith only [hi,hD,hg₂]

end KS.Stability
