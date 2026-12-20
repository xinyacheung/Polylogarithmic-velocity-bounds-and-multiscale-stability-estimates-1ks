import KS.Stability.Clamped.DaviesEndpointLimit
import KS.Stability.PhysicalSpace.SlopeFixedKernel

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ENNReal Topology
namespace KS.Stability

/-- Both elapsed endpoints, including zero, have the actual rough L²
mass as the limit for every bounded measurable observation weight. -/
theorem slope_endpoint_limit {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
    (F : C(ι,L2)) (t : ι) (w : ℝ → ℝ) (hw : MemLp w ∞ volume) :
    let ε := fun n : ℕ => ((n : ℝ)+1)⁻¹
    let ρ := fun n => physicalLinearizedHeightMollifier (ε n) (by dsimp [ε]; positivity)
    Tendsto (fun n => ∫ x, w x*(conservative_convolution (F t) (ρ n) x)^2) atTop
      (𝓝 (∫ x, w x*((F t x).re)^2)) := by
  intro ε ρ
  let V := fun n => conservative_convolution (F t) (ρ n)
  let f := fun x => (F t x).re
  have hf : MemLp f 2 volume := Complex.reCLM.comp_memLp (F t)
  have hρ (n : ℕ) := physicalLinearizedHeightMollifier_spec (ε n) (show 0 < ε n by dsimp [ε]; positivity)
  have hV (n : ℕ) : MemLp (V n) 2 volume := by
    have hc := smooth_real_convolution 1 (F t) ((Lp.memLp (F t)).locallyIntegrable (by norm_num)) (ρ n) (hρ n).1
    obtain ⟨_,_,hi⟩ := slope_fixed_kernel_sq (ρ n) (hρ n).1 0
    exact (memLp_two_iff_integrable_sq hc.continuous.aestronglyMeasurable).mpr (hi (F t)).1
  have he (η : ℝ) (hη : 0 < η) : ∀ᶠ n in atTop, (∫ x, (V n x-f x)^2) ≤ η^2 := by
    obtain ⟨r,hr,hsmall⟩ := compact_centered_tests F hη
    have hz : Tendsto ε atTop (𝓝 0) := by simpa only [ε,one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    filter_upwards [hz.eventually (gt_mem_nhds hr)] with n hn
    obtain ⟨_,hi,hp,hm,hs⟩ := hρ n
    have htest := (hsmall (ρ n) (ε n) hn hp hi hm hs t).2
    have hv (x : ℝ) : V n x = (schwartzTestL2 (centeredLinearizedHeightKernel (ρ n) x) (F t)).re :=
      (L2_conservative_test (F t) (ρ n) x).symm
    simpa only [hv,f] using htest
  have hlim := toLp_of_sq_error volume V f hV hf he
  have H := strong_jet_pairing volume w hw _ _ _ _ hlim hlim
  have heq (g : ℝ → ℝ) (hg : MemLp g 2 volume) :
      (∫ x, w x*(hg.toLp g x)*(hg.toLp g x)) = ∫ x, w x*(g x)^2 := by
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]; ring
  rw [heq f hf] at H
  exact H.congr (fun n => heq (V n) (hV n))

end KS.Stability