import KS.Stability.Estimates.StrongJetPairing
import KS.Stability.Estimates.CompactL2Translation
import KS.Stability.PhysicalSpace.LinearizedHeightMollifier
import KS.Stability.PhysicalSpace.LinearizedHeightRegularizedL2
import KS.Stability.PhysicalSpace.LayerCutoffTrace

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace KS.Stability

/-- Remove the mollifier in a full-line endpoint energy of the actual primitive.
Only positivity of the physical time is required; elapsed time may be zero. -/
theorem physicalLayer_unsmoothed_trace {k : ℕ}
    (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) (t : TimeInterval T)
    (ht : 0 < (s : ℝ) + (t : ℝ)) (h θ : Fin k → ℝ)
    (hh : ∀ j, 0 < h j) (hθ : ∀ j, 0 ≤ θ j) :
    let b := fun x => ∑ j, physicalKSHeightWeight φ₀ hφ (h j) (θ j) ((s : ℝ) + t) x
    let ε := fun n : ℕ => ((n : ℝ)+1)⁻¹
    let ρ := fun n => physicalLinearizedHeightMollifier (ε n) (by dsimp [ε]; positivity)
    let V := fun n => linearizedHeightRegularizedValue φ₀ hφ s T P₀ P
      (centeredLinearizedHeightKernel (ρ n)) ((s : ℝ) + t)
    Tendsto (fun n => ∫ x, (Real.exp (-b x)*V n x)^2/2) atTop
      (𝓝 (∫ x, (Real.exp (-b x)*(h1ToL2 (P t) x).re)^2/2)) := by
  dsimp only
  let b := fun x => ∑ j, physicalKSHeightWeight φ₀ hφ (h j) (θ j) ((s : ℝ) + t) x
  let ε := fun n : ℕ => ((n : ℝ)+1)⁻¹
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  let ρ := fun n => physicalLinearizedHeightMollifier (ε n) (hε n)
  let V := fun n => linearizedHeightRegularizedValue φ₀ hφ s T P₀ P
    (centeredLinearizedHeightKernel (ρ n)) ((s : ℝ) + t)
  let F : C(TimeInterval T,L2) := ⟨fun y => h1ToL2 (P y),h1ToL2.continuous.comp P.continuous⟩
  let f := fun x => (F t x).re
  have hf : MemLp f 2 volume := Complex.reCLM.comp_memLp (F t)
  have hρ (n : ℕ) := physicalLinearizedHeightMollifier_spec (ε n) (hε n)
  have hV (n : ℕ) : MemLp (V n) 2 volume := by
    have hc := hP.regularizedValue_contDiff_four φ₀ hφ s T P₀ P (ρ n) (hρ n).1 t
    obtain ⟨_,_,hi⟩ := hP.regularized_jet_sq_integral φ₀ hφ s T P₀ P (ρ n)
      (hρ n).1 (hρ n).2.1 0
    apply (memLp_two_iff_integrable_sq hc.continuous.aestronglyMeasurable).mpr
    simpa only [iteratedDeriv_zero] using (hi t).1
  have he (η : ℝ) (hη : 0 < η) : ∀ᶠ n in atTop, (∫ x, (V n x-f x)^2) ≤ η^2 := by
    obtain ⟨r,hr,hsmall⟩ := compact_centered_tests F hη
    have hz : Tendsto ε atTop (𝓝 0) := by simpa only [ε,one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    filter_upwards [hz.eventually (gt_mem_nhds hr)] with n hn
    obtain ⟨_,hi,hp,hm,hs⟩ := hρ n
    have htest := (hsmall (ρ n) (ε n) hn hp hi hm hs t).2
    have hv (x : ℝ) : V n x = (schwartzTestL2 (centeredLinearizedHeightKernel (ρ n) x) (F t)).re :=
      hP.regularizedValue_at φ₀ hφ s T P₀ P _ t x
    simpa only [hv,f] using htest
  have hlim := toLp_of_sq_error volume V f hV hf he
  let c := fun x => Real.exp (-b x)^2/2
  have hbd := (physicalKSLayerWeight_spatial φ₀ hφ h θ hh ht).1
  have hc : MemLp c ∞ volume := by
    have hm : Measurable c := ((Real.continuous_exp.measurable.comp hbd.continuous.measurable.neg).pow_const 2).div_const 2
    apply memLp_top_of_bound hm.aestronglyMeasurable (1/2 : ℝ)
    apply Eventually.of_forall
    intro x
    change ‖Real.exp (-b x)^2/2‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity)]
    have hbx : -b x ≤ 0 := neg_nonpos.mpr (physicalKSLayerWeight_nonneg φ₀ hφ h θ hh hθ ht x)
    have hexp : Real.exp (-b x) ≤ 1 := Real.exp_le_one_iff.mpr hbx
    have H := pow_le_pow_left₀ (Real.exp_nonneg _) hexp 2
    exact div_le_div_of_nonneg_right (H.trans_eq (one_pow 2)) (by norm_num)
  have hm := strong_jet_pairing volume c hc _ _ _ _ hlim hlim
  have hr (w : ℝ → ℝ) (hw : MemLp w 2 volume) :
      (∫ x, c x * (hw.toLp w x) * (hw.toLp w x)) = ∫ x, (Real.exp (-b x)*w x)^2/2 := by
    apply integral_congr_ae
    filter_upwards [hw.coeFn_toLp] with x hx
    rw [hx]
    dsimp only [c]
    ring
  rw [hr f hf] at hm
  exact hm.congr (fun n => hr (V n) (hV n))


end KS.Stability
