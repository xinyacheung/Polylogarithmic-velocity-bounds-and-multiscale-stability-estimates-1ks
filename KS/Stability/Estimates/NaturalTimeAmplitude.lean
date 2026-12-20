import KS.Mathlib.ConvexIntegral
import KS.Semigroup.L2Semigroup
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace KS.Stability

/-- The epigraph of the physical essential amplitude on the true
L² carrier. It is defined by a.e. bounds and involves no choice
of a joint space-time representative. -/
def l2AmplitudeEpigraph : Set (L2 × ℝ) :=
  {p | ∀ᵐ x ∂volume, ‖p.1 x‖ ≤ p.2}

theorem l2AmplitudeEpigraph_closed : IsClosed l2AmplitudeEpigraph := by
  apply isSeqClosed_iff_isClosed.mp
  intro F p hF hp
  have hf : Tendsto (fun n => (F n).1) atTop (𝓝 p.1) :=
    continuous_fst.continuousAt.tendsto.comp hp
  have ha : Tendsto (fun n => (F n).2) atTop (𝓝 p.2) :=
    continuous_snd.continuousAt.tendsto.comp hp
  obtain ⟨sub,hs,hsub⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  have H (n : ℕ) : ∀ᵐ x ∂volume, ‖(F n).1 x‖ ≤ (F n).2 := hF n
  change ∀ᵐ x ∂volume, ‖p.1 x‖ ≤ p.2
  filter_upwards [hsub,ae_all_iff.mpr H] with x hx hBx
  exact le_of_tendsto_of_tendsto' hx.norm (ha.comp hs.tendsto_atTop)
    (fun n => hBx (sub n))

theorem l2AmplitudeEpigraph_convex : Convex ℝ l2AmplitudeEpigraph := by
  intro p hp q hq a b ha hb _
  change ∀ᵐ x ∂volume, ‖p.1 x‖ ≤ p.2 at hp
  change ∀ᵐ x ∂volume, ‖q.1 x‖ ≤ q.2 at hq
  change ∀ᵐ x ∂volume, ‖(a • p.1+b • q.1) x‖ ≤ a*p.2+b*q.2
  filter_upwards [hp,hq,Lp.coeFn_add (a • p.1) (b • q.1),Lp.coeFn_smul a p.1,Lp.coeFn_smul b q.1]
    with x hpx hqx habs hax hbx
  rw [habs]
  change ‖(a • p.1) x+(b • q.1) x‖ ≤ _
  rw [hax,hbx]
  change ‖a • p.1 x+b • q.1 x‖ ≤ _
  exact (norm_add_le _ _).trans (by
    simp only [norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
    exact add_le_add (mul_le_mul_of_nonneg_left hpx ha) (mul_le_mul_of_nonneg_left hqx hb))

/-- The Bochner forcing integral propagates a time-dependent amplitude
bound in the same L² carrier. This covers the Duhamel interval with
a true integrable singular kernel bound. -/
theorem l2_integral_amplitude_of_finite_measure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [NeZero μ]
    (F : X → L2) (B : X → ℝ) (hF : Integrable F μ) (hB : Integrable B μ)
    (h : ∀ᵐ t ∂μ, ∀ᵐ x ∂volume, ‖F t x‖ ≤ B t) :
    ∀ᵐ x ∂volume, ‖(∫ t, F t ∂μ) x‖ ≤ ∫ t, B t ∂μ := by
  have hmem : ∀ᵐ t ∂μ, (F t,B t) ∈ l2AmplitudeEpigraph := h
  have hav := l2AmplitudeEpigraph_convex.average_mem l2AmplitudeEpigraph_closed hmem
    (hF.prodMk hB)
  rw [average_eq,integral_pair hF hB] at hav
  let c := μ.real univ
  have hc : 0 < c := by
    exact ENNReal.toReal_pos (NeZero.ne (μ univ)) (measure_ne_top μ _)
  let U := ∫ t, F t ∂μ
  let P := ∫ t, B t ∂μ
  change ∀ᵐ x ∂volume, ‖(c⁻¹ • U) x‖ ≤ c⁻¹*P at hav
  change ∀ᵐ x ∂volume, ‖U x‖ ≤ P
  filter_upwards [hav,Lp.coeFn_smul (c⁻¹) U] with x hx hax
  rw [hax] at hx
  change ‖c⁻¹ • U x‖ ≤ c⁻¹*P at hx
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hc.le)] at hx
  exact (mul_le_mul_iff_right₀ (inv_pos.mpr hc)).mp hx


end KS.Stability
