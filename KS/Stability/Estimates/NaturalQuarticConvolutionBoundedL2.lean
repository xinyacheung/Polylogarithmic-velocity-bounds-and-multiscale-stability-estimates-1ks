import KS.Stability.Estimates.NaturalQuarticConvolutionL2
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open MeasureTheory Set Filter
open scoped FourierTransform Convolution ENNReal Topology

namespace KS.Stability

/-- Cut a bounded L² input on finite real intervals without increasing
its amplitude, and converge in the actual L² carrier. -/
theorem boundedL2_support_approximation (f : ℝ → ℂ) (hf : MemLp f 2 volume)
    (A : ℝ) (hA : 0 ≤ A) (hfa : ∀ x, ‖f x‖ ≤ A) :
    ∃ (F : ℕ → ℝ → ℂ) (hF : ∀ n, MemLp (F n) 2 volume),
      (∀ n, Integrable (F n)) ∧ (∀ n x, ‖F n x‖ ≤ A) ∧
        Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 (hf.toLp f)) := by
  let I := fun n : ℕ => Icc (-(n : ℝ)) (n : ℝ)
  let F := fun n => (I n).indicator f
  have hm (n : ℕ) : MeasurableSet (I n) := measurableSet_Icc
  have hF (n : ℕ) : MemLp (F n) 2 volume := hf.indicator (hm n).nullMeasurableSet
  have hFb (n : ℕ) (x : ℝ) : ‖F n x‖ ≤ A := by
    by_cases h : x ∈ I n
    · simpa only [F,indicator_of_mem h] using hfa x
    · simpa only [F,indicator_of_notMem h,norm_zero] using hA
  have hFi (n : ℕ) : Integrable (F n) := by
    have H : Integrable ((I n).indicator fun _ : ℝ => A) :=
      (integrableOn_const (measure_Icc_lt_top : volume (I n) < ⊤).ne).integrable_indicator (hm n)
    refine H.mono' (hF n).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    by_cases h : x ∈ I n
    · simpa only [F,indicator_of_mem h] using hfa x
    · simp [F,indicator_of_notMem h]
  refine ⟨F,hF,hFi,hFb,?_⟩
  let d := fun (n : ℕ) (x : ℝ) => ‖F n x-f x‖^2
  have hmD (n : ℕ) : AEStronglyMeasurable (d n) volume :=
    ((hF n).aestronglyMeasurable.sub hf.aestronglyMeasurable).norm.pow 2
  have hdom (n : ℕ) : ∀ᵐ x ∂volume, ‖d n x‖ ≤ ‖f x‖^2 := by
    apply Eventually.of_forall
    intro x
    by_cases h : x ∈ I n
    · simp [d,F,indicator_of_mem h]
    · simp [d,F,indicator_of_notMem h,Real.norm_of_nonneg (sq_nonneg ‖f x‖)]
  have hDlim : ∀ᵐ x ∂volume, Tendsto (fun n => d n x) atTop (𝓝 0) := by
    apply Eventually.of_forall
    intro x
    obtain ⟨n,hn⟩ := exists_nat_ge |x|
    have hsmall : (fun m => d m x) =ᶠ[atTop] fun _ => 0 := by
      filter_upwards [eventually_ge_atTop n] with m hm
      have hI : x ∈ I m := abs_le.mp (hn.trans (by exact_mod_cast hm))
      simp [d,F,indicator_of_mem hI]
    exact tendsto_const_nhds.congr' hsmall.symm
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hInt : Tendsto (fun n => ∫ x, d n x) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (fun x => ‖f x‖^2) hmD hi hdom hDlim
  have he (n : ℕ) : ‖(hF n).toLp (F n)-hf.toLp f‖ = Real.sqrt (∫ x, d n x) := by
    rw [← MemLp.toLp_sub,Lp.norm_def]
    have hn := (hF n).sub hf
    rw [eLpNorm_congr_ae hn.coeFn_toLp,hn.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat,Pi.sub_apply]
    rw [ENNReal.toReal_ofReal (by positivity)]
    rw [Real.sqrt_eq_rpow,one_div]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun x => Real.rpow_natCast ‖F n x-f x‖ 2
  apply (tendsto_iff_norm_sub_tendsto_zero).mpr
  rw [show (fun n => ‖(hF n).toLp (F n)-hf.toLp f‖) = fun n => Real.sqrt (∫ x, d n x) from funext he]
  have hSqrt := (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp hInt
  simpa only [Real.sqrt_zero,Function.comp_def] using hSqrt

/-- Pass the pointwise kernel amplitude bound to the exact L²
multiplier. No L¹ assumption on the initial profile is retained. -/
theorem boundedFourierMultiplier_kernel_amplitude (g f : ℝ → ℂ)
    (hg : Continuous g) (hgi : Integrable g) (hK : Integrable (𝓕⁻ g))
    (hgb : MemLp g ∞ volume) (hf : MemLp f 2 volume)
    (A : ℝ) (hA : 0 ≤ A) (hfa : ∀ x, ‖f x‖ ≤ A) :
    ∀ᵐ x ∂volume, ‖boundedFourierMultiplier g hgb (hf.toLp f) x‖ ≤ A*(∫ y, ‖𝓕⁻ g y‖) := by
  obtain ⟨F,hF,hFi,hFa,hFlim⟩ := boundedL2_support_approximation f hf A hA hfa
  let W := boundedFourierMultiplier g hgb
  let Z := fun n => W ((hF n).toLp (F n))
  have hZ : Tendsto Z atTop (𝓝 (W (hf.toLp f))) := W.continuous.continuousAt.tendsto.comp hFlim
  have hBound (n : ℕ) : ∀ᵐ x ∂volume, ‖Z n x‖ ≤ A*(∫ y, ‖𝓕⁻ g y‖) := by
    obtain ⟨hV,hEq,hB⟩ := inverseFourier_convolution_matches_L2 g (F n) hg hgi hK
      hgb (hFi n) (hF n) A hA (hFa n)
    change W ((hF n).toLp (F n)) = _ at hEq
    change ∀ᵐ x ∂volume, ‖W ((hF n).toLp (F n)) x‖ ≤ _
    rw [hEq]
    filter_upwards [hV.coeFn_toLp] with x hx
    rw [hx]
    exact hB x
  obtain ⟨sub,_,hsub⟩ := (tendstoInMeasure_of_tendsto_Lp hZ).exists_seq_tendsto_ae
  filter_upwards [hsub,ae_all_iff.mpr hBound] with x hx hBx
  exact le_of_tendsto' hx.norm (fun n => hBx (sub n))




end KS.Stability
