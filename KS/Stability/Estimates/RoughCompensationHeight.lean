import KS.Stability.Estimates.RoughCompensationDistribution
import KS.Stability.PhysicalSpace.L2Flow

open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace KS.Stability

/-- Compensated primitive for arbitrary sharp real L² data in the W34 H¹
graph. Reconstruction, the derivative and the single translation cost all
refer to the same height. -/
theorem rough_compensation_height (d : ℝ) (hd : 0 ≤ d) (f : realL2Space) :
    ∃! U : H1,
      ((h1ToL2 U : ℝ → ℂ) =ᵐ[volume] fun x => (translatedCompensatedPrimitive d (fun u => (f.val u).re) x : ℂ)) ∧
      ((h1D1 U : ℝ → ℂ) =ᵐ[volume] fun x => f.val x-f.val (x-d)) ∧
      star (h1ToL2 U) = h1ToL2 U ∧ ‖h1ToL2 U‖ ≤ d*‖f‖ := by
  let z := fun x => (f.val x).re
  let P := translatedCompensatedPrimitive d z
  let v := fun x => z x-z (x-d)
  have hz : MemLp z 2 volume := Complex.reCLM.comp_memLp f.val
  have hzm : Measurable z := Complex.continuous_re.measurable.comp (Lp.stronglyMeasurable f.val).measurable
  have mp : MeasurePreserving (fun x : ℝ => x-d) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-d)
  have hv : MemLp v 2 volume := hz.sub (hz.comp_measurePreserving mp)
  have hsq := translatedCompensatedPrimitive_sq_integral d hd z hzm ((memLp_two_iff_integrable_sq hz.aestronglyMeasurable).mp hz)
  have hPc : Continuous P := by
    rw [continuous_iff_continuousAt]
    intro x
    have H := ((rough_compensation_AC d z hz).1 (x-1) (x+1)).continuousOn
    rw [uIcc_of_le (by linarith : x-1 ≤ x+1)] at H
    exact (H x (show x ∈ Icc (x-1) (x+1) by constructor <;> linarith)).continuousAt
      (Icc_mem_nhds (by linarith) (by linarith))
  have hP : MemLp P 2 volume := (memLp_two_iff_integrable_sq hPc.aestronglyMeasurable).mpr hsq.1
  let a : L2 := (hP.ofReal (K := ℂ)).toLp _
  let b : L2 := (hv.ofReal (K := ℂ)).toLp _
  have ha : (a : ℝ → ℂ) =ᵐ[volume] fun x => (P x : ℂ) := (hP.ofReal (K := ℂ)).coeFn_toLp
  have hb : (b : ℝ → ℂ) =ᵐ[volume] fun x => (v x : ℂ) := (hv.ofReal (K := ℂ)).coeFn_toLp
  have hder := rough_compensation_distribution d hd z hz a b ha hb
  obtain ⟨U,hu,_⟩ := existsUnique_h1_firstDerivative_graph a b hder
  have him := (star_eq_self_iff_ae_im_eq_zero f.val).mp f.property
  have hf : ∀ᵐ x ∂volume, (z x : ℂ) = f.val x := by
    filter_upwards [him] with x hx using Complex.ext rfl (by simpa using hx.symm)
  refine ⟨U,⟨hu.1 ▸ ha,?_,?_,?_⟩,?_⟩
  · rw [hu.2]
    filter_upwards [hb,hf,mp.quasiMeasurePreserving.ae hf] with x hh hx hy
    simp only [hh,v,Complex.ofReal_sub,hx,hy]
  · rw [hu.1,star_eq_self_iff_ae_im_eq_zero]
    filter_upwards [ha] with x hx using by simp [hx]
  · rw [hu.1]
    have hmass : ‖a‖^2 = ∫ x, (P x)^2 := by
      rw [l2_norm_sq_eq_integral]
      apply integral_congr_ae
      filter_upwards [ha] with x hx using by simp [hx,Complex.norm_real,Real.norm_eq_abs]
    have hfMass : ‖f.val‖^2 = ∫ x, (z x)^2 := by
      rw [l2_norm_sq_eq_integral]
      apply integral_congr_ae
      filter_upwards [hf] with x hx using by rw [← hx]; simp
    have H : ‖a‖^2 ≤ d^2*‖f.val‖^2 := by rw [hmass,hfMass]; exact hsq.2
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd (norm_nonneg f))).mp (by rwa [mul_pow])
  · intro V hV
    apply h1ToL2_injective
    rw [hu.1]
    exact Lp.ext (hV.1.trans ha.symm)

end KS.Stability
