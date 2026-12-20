import KS.Stability.PhysicalSpace.SlopeTestDerivative
import KS.Stability.PhysicalSpace.SlopeCommutatorSlice

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal
namespace KS.Stability

/-- Uniform in the receiver region and the outer cutoff: the genuine
conservative flux commutator costs only O(ε) against the energy test. -/
theorem slope_cut_commutator_pair :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (R m o : ℝ) (V U : ℝ → ℝ) (K : ℝ≥0) (z : L2)
      (ρ : Schwartz) (ε : ℝ) (Ω : Set ℝ), 1 ≤ R → |m|=1 →
      Differentiable ℝ V → Integrable (fun x => (V x)^2) volume →
      Integrable (fun x => (deriv V x)^2) volume → LipschitzWith K U →
      0 < ε → (∀ r, 0 ≤ (ρ r).re) → (∫ r, (ρ r).re)=1 → (∀ r, ε < |r| → (ρ r).re=0) →
      let χ := physicalLinearizedHeightCutoff R
      let w := daviesWeight m o
      let Y := χ*V
      let J := fun x => χ x*(deriv w x*Y x+w x*deriv Y x)
      let C := centeredLinearizedHeightDriftError ρ U (fun x => (z x).re)
      (∫ x in Ω, |C x*J x|) ≤ ε*((K:ℝ)^2*‖z‖^2+B*((∫ x,(V x)^2)+(∫ x,(deriv V x)^2))) := by
  obtain ⟨B,hB,H⟩ := slope_test_deriv_cap
  refine ⟨B,hB,?_⟩
  intro R m o V U K z ρ ε Ω hR hm hd hi hi' hK hε hp hmass hs χ w Y J C
  have HC := slope_commutator_slice U K hK z ρ ε hp hmass hs
  let G := fun x => (C x)^2/ε + ε*B*((V x)^2+(deriv V x)^2)
  have hc : Integrable (fun x => (C x)^2) volume := HC.1
  have hg : Integrable G volume := (hc.div_const ε).add ((hi.add hi').const_mul (ε*B))
  have hg₀ (x : ℝ) : 0 ≤ G x := by dsimp [G]; positivity
  have hpt (x : ℝ) : |C x*J x| ≤ G x := by
    have hj : (J x)^2 ≤ B*((V x)^2+(deriv V x)^2) := H R x m o V hR hm hd
    have hh := sq_nonneg (|C x|-ε*|J x|)
    rw [sub_sq,mul_pow,sq_abs,sq_abs] at hh
    dsimp only [G]; rw [abs_mul]
    apply (mul_le_mul_iff_of_pos_right hε).mp
    rw [add_mul,div_mul_cancel₀ _ hε.ne']
    nlinarith only [hh,mul_le_mul_of_nonneg_left hj (sq_nonneg ε),sq_nonneg (C x),mul_nonneg (sq_nonneg ε) (sq_nonneg (J x))]
  have h := integral_mono_of_nonneg (μ := volume.restrict Ω) (.of_forall fun x => abs_nonneg (C x*J x))
    hg.integrableOn (.of_forall hpt)
  refine h.trans ((setIntegral_le_integral hg (.of_forall hg₀)).trans ?_)
  dsimp only [G]
  rw [integral_add (f := fun x => (C x)^2/ε) (g := fun x => ε*B*((V x)^2+(deriv V x)^2)) (hc.div_const ε) ((hi.add hi').const_mul (ε*B)),integral_div,integral_const_mul,
    integral_add hi hi']
  have hb : (∫ x,(C x)^2) ≤ ((K:ℝ)*ε)^2*‖z‖^2 := HC.2
  apply (mul_le_mul_iff_of_pos_right hε).mp
  rw [add_mul,div_mul_cancel₀ _ hε.ne']
  nlinarith only [hb]

end KS.Stability
