import KS.Stability.PhysicalSpace.LinearizedHeightWeakJet
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.MonotoneConvergence

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace KS.Stability

/-- Complete the same weak-jet density into a nonnegative highest-order
square and a remainder depending only on the value and first derivative. -/
theorem linearizedHeightWeakJetDensity_dissipative_split
    (b A H m v v₁ v₂ : ℝ) :
    let T := 2*A*v₁+(H-2*A^2)*v
    linearizedHeightWeakJetDensity b A H m v v₁ v₂ =
      -Real.exp (-2*b)*(v₂-T)^2 +
      Real.exp (-2*b)*(T^2+v₁^2-2*A*v₁*v+m*v^2) := by
  dsimp only [linearizedHeightWeakJetDensity]
  ring

/-- Extend the dissipative integral from an increasing exhaustion.
The highest-order term only needs integrability on the smaller sets;
the genuine lower-order term is integrable on the full domain. -/
theorem signed_energy_extend_from_positive_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : ℕ → Set Ω) (hS : ∀ n, MeasurableSet (S n))
    (hmono : Monotone S) (hcover : ∀ᵐ x ∂μ, ∃ n, x ∈ S n)
    (D R : Ω → ℝ) (hD : Measurable D) (hD₀ : ∀ x, 0 ≤ D x)
    (hDi : ∀ n, IntegrableOn D (S n) μ) (hR : Integrable R μ)
    (e : ℕ → ℝ) (E : ℝ) (hE : Tendsto e atTop (𝓝 E))
    (he : ∀ n, (∫ x in S n, R x ∂μ) - (∫ x in S n, D x ∂μ) = e n) :
    Integrable D μ ∧ (∫ x, R x ∂μ) - (∫ x, D x ∂μ) = E := by
  have hRlim : Tendsto (fun n => ∫ x in S n, R x ∂μ) atTop (𝓝 (∫ x, R x ∂μ)) := by
    simp_rw [← integral_indicator (hS _)]
    apply tendsto_integral_of_dominated_convergence (fun x => ‖R x‖)
    · exact fun n => hR.aestronglyMeasurable.indicator (hS n)
    · exact hR.norm
    · intro n
      exact Eventually.of_forall fun x => norm_indicator_le_norm_self _ _
    · filter_upwards [hcover] with x hx
      obtain ⟨N,hN⟩ := hx
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      simp only [Set.indicator_of_mem (hmono hn hN)]
  let d := fun n => ∫ x in S n, D x ∂μ
  let L := (∫ x, R x ∂μ)-E
  have hDlim : Tendsto d atTop (𝓝 L) :=
    (hRlim.sub hE).congr (fun n => by dsimp only [d]; linarith only [he n])
  have hd₀ (n : ℕ) : 0 ≤ d n := integral_nonneg hD₀
  let f := fun x => ENNReal.ofReal (D x)
  let fS := fun n => (S n).indicator f
  have hfm : ∀ n, Measurable (fS n) :=
    fun n => hD.ennreal_ofReal.indicator (hS n)
  have hfmono : Monotone fS := by
    intro n m hnm x
    by_cases hn : x ∈ S n
    · rw [show fS n x = f x from Set.indicator_of_mem hn _,
        show fS m x = f x from Set.indicator_of_mem (hmono hnm hn) _]
    · change (S n).indicator f x ≤ _
      rw [Set.indicator_of_notMem hn]
      positivity
  have hfEq : f =ᵐ[μ] fun x => ⨆ n, fS n x := by
    filter_upwards [hcover] with x hx
    obtain ⟨n,hn⟩ := hx
    apply le_antisymm
    · exact (show f x = fS n x from (Set.indicator_of_mem hn _).symm).le.trans
        (le_iSup (fun k : ℕ => fS k x) n)
    · apply iSup_le
      intro i
      change (S i).indicator f x ≤ f x
      by_cases hi : x ∈ S i
      · rw [Set.indicator_of_mem hi]
      · rw [Set.indicator_of_notMem hi]
        positivity
  have hLin : (∫⁻ x, f x ∂μ) = ⨆ n, ENNReal.ofReal (d n) := by
    rw [lintegral_congr_ae hfEq,lintegral_iSup hfm hfmono]
    congr 1
    funext n
    rw [lintegral_indicator (hS n)]
    exact (ofReal_integral_eq_lintegral_ofReal (hDi n) (Eventually.of_forall hD₀)).symm
  have hrealmono : Monotone (fun n => ENNReal.ofReal (d n)) := by
    intro n m hnm
    exact ENNReal.ofReal_le_ofReal (setIntegral_mono_set (hDi m)
      (Eventually.of_forall hD₀) (Eventually.of_forall (hmono hnm)))
  have hbase : (⨆ n, ENNReal.ofReal (d n)) = ENNReal.ofReal L :=
    tendsto_nhds_unique (tendsto_atTop_iSup hrealmono) (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hDlim)
  have hDf : HasFiniteIntegral D μ := by
    apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hD₀)).mpr
    change (∫⁻ x, f x ∂μ) < ⊤
    rw [hLin,hbase]
    exact ENNReal.ofReal_lt_top
  have hDall : Integrable D μ := ⟨hD.aestronglyMeasurable,hDf⟩
  refine ⟨hDall,?_⟩
  have hL : 0 ≤ L := ge_of_tendsto hDlim (Eventually.of_forall hd₀)
  have hi : ENNReal.ofReal (∫ x, D x ∂μ) = ENNReal.ofReal L := by
    rw [ofReal_integral_eq_lintegral_ofReal hDall (Eventually.of_forall hD₀),hLin,hbase]
  have hEq : (∫ x, D x ∂μ) = L := by
    have hh := congrArg ENNReal.toReal hi
    rwa [ENNReal.toReal_ofReal (integral_nonneg hD₀),ENNReal.toReal_ofReal hL] at hh
  rw [hEq]
  dsimp [L]
  ring


end KS.Stability
