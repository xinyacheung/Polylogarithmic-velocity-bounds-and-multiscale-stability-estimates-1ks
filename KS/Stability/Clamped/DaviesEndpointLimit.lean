import KS.Stability.Estimates.UnsmoothedTrace

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ENNReal Topology
namespace KS.Stability

/-- Strong physical endpoint convergence tested against any bounded
spatial weight, including at the initial elapsed endpoint. -/
theorem davies_endpoint_limit (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T,H1)) (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P)
    (t : TimeInterval T) (w : ℝ → ℝ) (hw : MemLp w ∞ volume) :
    let ε := fun n : ℕ => ((n : ℝ)+1)⁻¹
    let ρ := fun n => physicalLinearizedHeightMollifier (ε n) (by dsimp [ε]; positivity)
    let V := fun n => linearizedHeightRegularizedValue φ₀ hφ s T P₀ P
      (centeredLinearizedHeightKernel (ρ n)) ((s : ℝ)+t)
    Tendsto (fun n => ∫ x, w x*(V n x)^2) atTop (𝓝 (∫ x, w x*((h1ToL2 (P t) x).re)^2)) := by
  dsimp only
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
  have H := strong_jet_pairing volume w hw _ _ _ _ hlim hlim
  have heq (g : ℝ → ℝ) (hg : MemLp g 2 volume) :
      (∫ x, w x*(hg.toLp g x)*(hg.toLp g x)) = ∫ x, w x*(g x)^2 := by
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]; ring
  rw [heq f hf] at H
  exact H.congr (fun n => heq (V n) (hV n))

end KS.Stability