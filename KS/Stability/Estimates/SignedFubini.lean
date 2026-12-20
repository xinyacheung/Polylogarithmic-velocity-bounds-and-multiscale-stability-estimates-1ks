import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Filter

namespace KS.Stability

/-- Integrate all six signed slice terms separately on a common time slab. -/
theorem signed_fubini (ν : Measure ℝ) [SFinite ν]
    (M D S G q N : ℝ × ℝ → ℝ) (K : ℝ)
    (hM : Integrable M (ν.prod volume)) (hD : Integrable D (ν.prod volume))
    (hS : Integrable S (ν.prod volume)) (hG : Integrable G (ν.prod volume))
    (hq : Integrable q (ν.prod volume)) (hN : Integrable N (ν.prod volume))
    (h : ∀ᵐ t ∂ν, (∫ x, M (t,x))+(∫ x, D (t,x))/4+(∫ x, S (t,x))/8+(∫ x, G (t,x))/2 ≤
      (∫ x, q (t,x))/2+K*(∫ x, N (t,x))) :
    (∫ p, M p ∂ν.prod volume)+(∫ p, D p ∂ν.prod volume)/4+(∫ p, S p ∂ν.prod volume)/8+
      (∫ p, G p ∂ν.prod volume)/2 ≤ (∫ p, q p ∂ν.prod volume)/2+K*(∫ p, N p ∂ν.prod volume) := by
  let I := fun (f : ℝ × ℝ → ℝ) t => ∫ x, f (t,x)
  have hi {f : ℝ × ℝ → ℝ} (hf : Integrable f (ν.prod volume)) : Integrable (I f) ν :=
    hf.integral_prod_left
  have H := integral_mono_ae ((((hi hM).add ((hi hD).div_const 4)).add ((hi hS).div_const 8)).add
    ((hi hG).div_const 2)) (((hi hq).div_const 2).add ((hi hN).const_mul K)) h
  change (∫ t, I M t+I D t/4+I S t/8+I G t/2 ∂ν) ≤ ∫ t, I q t/2+K*I N t ∂ν at H
  rw [integral_add (f := fun t => I M t+I D t/4+I S t/8)
    (((hi hM).add ((hi hD).div_const 4)).add ((hi hS).div_const 8)) ((hi hG).div_const 2),
    integral_add (f := fun t => I M t+I D t/4) ((hi hM).add ((hi hD).div_const 4)) ((hi hS).div_const 8),
    integral_add (hi hM) ((hi hD).div_const 4),integral_add ((hi hq).div_const 2) ((hi hN).const_mul K)] at H
  simp only [integral_div,integral_const_mul] at H
  simpa only [integral_prod _ hM,integral_prod _ hD,integral_prod _ hS,integral_prod _ hG,
    integral_prod _ hq,integral_prod _ hN,I] using H

end KS.Stability
