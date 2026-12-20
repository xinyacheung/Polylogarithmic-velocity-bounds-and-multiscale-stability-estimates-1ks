import KS.Stability.PhysicalSpace.LinearizedHeightInitialTraceLimit
import Mathlib.MeasureTheory.Function.Holder

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace KS.Stability

/-- Exhaustion in the actual six-term jet form. Only the two low jets
are required to have finite energy over the initial-time slab. -/
theorem weak_jet_energy_extend_from_positive_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : ℕ → Set Ω) (hS : ∀ n, MeasurableSet (S n))
    (hmono : Monotone S) (hcover : ∀ᵐ x ∂μ, ∃ n, x ∈ S n)
    (b A H m v v₁ v₂ : Ω → ℝ)
    (hb : Measurable b) (hA : Measurable A) (hH : Measurable H) (hm : Measurable m)
    (hv : Measurable v) (hv₁ : Measurable v₁) (hv₂ : Measurable v₂)
    (K : ℝ)
    (hK : ∀ᵐ x ∂μ, |b x| ≤ K ∧ |A x| ≤ K ∧ |H x| ≤ K ∧ |m x| ≤ K)
    (h₀ : MemLp v 2 μ) (h₁ : MemLp v₁ 2 μ)
    (h₂ : ∀ n, MemLp v₂ 2 (μ.restrict (S n)))
    (e : ℕ → ℝ) (E : ℝ) (he : Tendsto e atTop (𝓝 E))
    (hE : ∀ n, (∫ x in S n, linearizedHeightWeakJetDensity (b x) (A x) (H x) (m x)
      (v x) (v₁ x) (v₂ x) ∂μ) = e n) :
    MemLp v₂ 2 μ ∧ (∫ x, linearizedHeightWeakJetDensity (b x) (A x) (H x) (m x)
      (v x) (v₁ x) (v₂ x) ∂μ) = E := by
  let c := fun x => Real.exp (-2*b x)
  let c' := fun x => Real.exp (2*b x)
  have hc : Measurable c := Real.continuous_exp.measurable.comp (measurable_const.mul hb)
  have hc' : Measurable c' := Real.continuous_exp.measurable.comp (measurable_const.mul hb)
  have hC : MemLp c ∞ μ := by
    apply memLp_top_of_bound hc.aestronglyMeasurable (Real.exp (2*K))
    filter_upwards [hK] with x hx
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hx.1).1])
  have hC' : MemLp c' ∞ μ := by
    apply memLp_top_of_bound hc'.aestronglyMeasurable (Real.exp (2*K))
    filter_upwards [hK] with x hx
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hx.1).2])
  have hAm := memLp_top_of_bound hA.aestronglyMeasurable K (hK.mono fun _ hx => hx.2.1)
  have hHm := memLp_top_of_bound hH.aestronglyMeasurable K (hK.mono fun _ hx => hx.2.2.1)
  have hMm := memLp_top_of_bound hm.aestronglyMeasurable K (hK.mono fun _ hx => hx.2.2.2)
  have hAsq : MemLp (fun x => A x ^ 2) ∞ μ := by
    simpa only [sq] using hAm.fun_mul (r := ∞) hAm
  let T := fun x => 2*A x*v₁ x+(H x-2*A x^2)*v x
  have hT : MemLp T 2 μ := ((hAm.const_mul 2).fun_mul (r := 2) h₁).add
      ((hHm.sub (hAsq.const_mul 2)).fun_mul (r := 2) h₀)
  have hTm : Measurable T :=
    (((measurable_const.mul hA).mul hv₁).add ((hH.sub (measurable_const.mul (hA.pow_const 2))).mul hv))
  let D := fun x => c x*(v₂ x-T x)^2
  let R := fun x => c x*(T x^2+v₁ x^2-2*A x*v₁ x*v x+m x*v x^2)
  have hRm : MemLp R 1 μ := by
    have H₀ : MemLp (fun x => v x^2) 1 μ := by simpa only [sq] using h₀.fun_mul (r := 1) h₀
    have H₁ : MemLp (fun x => v₁ x^2) 1 μ := by simpa only [sq] using h₁.fun_mul (r := 1) h₁
    have HT : MemLp (fun x => T x^2) 1 μ := by simpa only [sq] using hT.fun_mul (r := 1) hT
    exact hC.fun_mul (((HT.add H₁).sub (((hAm.const_mul 2).fun_mul (r := 2) h₁).fun_mul (r := 1) h₀)).add
      (hMm.fun_mul (r := 1) H₀))
  have hRi := memLp_one_iff_integrable.mp hRm
  have hDi (n : ℕ) : IntegrableOn D (S n) μ := by
    have hk : MemLp (fun x => v₂ x-T x) 2 (μ.restrict (S n)) := (h₂ n).sub (hT.restrict _)
    have hk' : MemLp (fun x => (v₂ x-T x)^2) 1 (μ.restrict (S n)) := by
      simpa only [sq] using hk.fun_mul (r := 1) hk
    exact memLp_one_iff_integrable.mp ((hC.restrict (S n)).fun_mul (r := 1) hk')
  have hDe : Measurable D := hc.mul ((hv₂.sub hTm).pow_const 2)
  have hsplit (x : Ω) : linearizedHeightWeakJetDensity (b x) (A x) (H x) (m x)
      (v x) (v₁ x) (v₂ x) = R x-D x := by
    rw [linearizedHeightWeakJetDensity_dissipative_split]
    dsimp only [R,D,c,T]
    ring
  have he' (n : ℕ) : (∫ x in S n, R x ∂μ)-(∫ x in S n, D x ∂μ) = e n := by
    rw [← integral_sub hRi.integrableOn (hDi n), ← hE n]
    exact integral_congr_ae (Eventually.of_forall fun x => (hsplit x).symm)
  obtain ⟨hDall,hEq⟩ :=
    signed_energy_extend_from_positive_tail μ S hS hmono hcover D R hDe (fun _ => by dsimp [D,c]; positivity)
      hDi hRi e E he he'
  have hvsub : MemLp (fun x => v₂ x-T x) 2 μ := by
    apply (memLp_two_iff_integrable_sq (hv₂.sub hTm).aestronglyMeasurable).mpr
    have hcD := memLp_one_iff_integrable.mp (hC'.fun_mul (r := 1) (memLp_one_iff_integrable.mpr hDall))
    apply hcD.congr
    apply Eventually.of_forall
    intro x
    change c' x*D x = (v₂ x-T x)^2
    rw [show c' x*D x = (Real.exp (2*b x)*Real.exp (-2*b x))*(v₂ x-T x)^2 by dsimp [c',D,c]; ring,
      ← Real.exp_add]
    simp
  refine ⟨?_,?_⟩
  · convert hvsub.add hT using 1
    funext x
    dsimp only [Pi.add_apply]
    ring
  · rw [← integral_sub hRi hDall] at hEq
    exact (integral_congr_ae (Eventually.of_forall hsplit)).trans hEq


end KS.Stability