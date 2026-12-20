import KS.Stability.PhysicalSpace.LinearizedHeightWeakJetInitialTrace

open MeasureTheory Filter
open scoped ENNReal

namespace KS.Stability

/-- Bounded measurable coefficients act on the three genuine L² jets
without requiring spatial pointwise smoothness of the second derivative. -/
theorem weak_jet_conjugated_L2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (b A H m v v₁ v₂ : Ω → ℝ)
    (hb : Measurable b) (hA : Measurable A) (hH : Measurable H) (hm : Measurable m)
    (K : ℝ) (hK : ∀ᵐ p ∂μ, |b p| ≤ K ∧ |A p| ≤ K ∧ |H p| ≤ K ∧ |m p| ≤ K)
    (h₀ : MemLp v 2 μ) (h₁ : MemLp v₁ 2 μ) (h₂ : MemLp v₂ 2 μ) :
    let Y := fun p => Real.exp (-b p)*v p
    let Y₂ := fun p => Real.exp (-b p)*(v₂ p-2*A p*v₁ p+(A p^2-H p)*v p)
    MemLp Y 2 μ ∧ MemLp Y₂ 2 μ ∧
      Integrable (fun p => linearizedHeightWeakJetDensity (b p) (A p) (H p) (m p)
        (v p) (v₁ p) (v₂ p)) μ := by
  dsimp only
  let c := fun p => Real.exp (-b p)
  have hc : MemLp c ∞ μ := by
    apply memLp_top_of_bound (Real.continuous_exp.measurable.comp hb.neg).aestronglyMeasurable (Real.exp K)
    filter_upwards [hK] with p hp
    change ‖Real.exp (-b p)‖ ≤ _
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hp.1).1])
  have ha := memLp_top_of_bound hA.aestronglyMeasurable K (hK.mono fun _ h => h.2.1)
  have hh := memLp_top_of_bound hH.aestronglyMeasurable K (hK.mono fun _ h => h.2.2.1)
  have hm' := memLp_top_of_bound hm.aestronglyMeasurable K (hK.mono fun _ h => h.2.2.2)
  have ha₂ : MemLp (fun p => A p^2) ∞ μ := by simpa only [sq] using ha.fun_mul (r := ∞) ha
  have hc₂ : MemLp (fun p => Real.exp (-2*b p)) ∞ μ := by
    have H (p : Ω) : Real.exp (-2*b p) = c p*c p := by
      dsimp only [c]
      rw [← Real.exp_add]
      congr 1
      ring
    simp_rw [H]
    exact hc.fun_mul (r := ∞) hc
  refine ⟨hc.fun_mul (r := 2) h₀, hc.fun_mul (r := 2)
    ((h₂.sub ((ha.const_mul 2).fun_mul (r := 2) h₁)).add ((ha₂.sub hh).fun_mul (r := 2) h₀)),?_⟩
  let t := fun p => 2*A p*v₁ p+(H p-2*A p^2)*v p
  have ht : MemLp t 2 μ := ((ha.const_mul 2).fun_mul (r := 2) h₁).add
    ((hh.sub (ha₂.const_mul 2)).fun_mul (r := 2) h₀)
  have hs {f : Ω → ℝ} (hf : MemLp f 2 μ) : MemLp (fun p => f p^2) 1 μ := by
    simpa only [sq] using hf.fun_mul (r := 1) hf
  have hD := hc₂.fun_mul (r := 1) (hs (h₂.sub ht))
  have hR := hc₂.fun_mul (r := 1)
    (((((hs ht).add (hs h₁)).sub (((ha.const_mul 2).fun_mul (r := 2) h₁).fun_mul (r := 1) h₀))).add
      (hm'.fun_mul (r := 1) (hs h₀)))
  apply memLp_one_iff_integrable.mp
  apply (hD.neg.add hR).ae_eq
  apply Eventually.of_forall
  intro p
  change -(Real.exp (-2*b p)*(v₂ p-t p)^2) +
      Real.exp (-2*b p)*(t p^2+v₁ p^2-2*A p*v₁ p*v p+m p*v p^2) = _
  rw [← neg_mul]
  exact (linearizedHeightWeakJetDensity_dissipative_split
    (b p) (A p) (H p) (m p) (v p) (v₁ p) (v₂ p)).symm


end KS.Stability