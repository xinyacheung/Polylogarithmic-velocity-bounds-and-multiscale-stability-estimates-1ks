import KS.Stability.Estimates.MovingGeometricStrongPairing
import KS.Stability.Estimates.CompactL2Translation

open Set Filter MeasureTheory SchwartzMap LineDeriv
open scoped NNReal ENNReal BigOperators Topology

namespace KS.Stability

/-- Each of the two actual endpoint energies in the moving frame has
its own strong limit. The bounded weight is the same at that endpoint
before and after removing the physical mollifier. -/
theorem IsPhysicalLinearizedHeight.actual_moving_endpoint_sq_limit
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T,H1))
    (hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P) (t : TimeInterval T)
    (p s₀ : ℝ) (W : ℝ → ℝ) (hW : MemLp W ∞ volume) :
    let a := (s : ℝ)+(t : ℝ)
    let ε := fun i : ℕ => (((i : ℝ)+1)⁻¹)
    let ρ := fun i => physicalLinearizedHeightMollifier (ε i) (by dsimp [ε]; positivity)
    let V := fun i => linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel (ρ i)) a
    Tendsto (fun i => ∫ x,W x*(V i (x+p*(a-s₀)))^2) atTop
      (𝓝 (∫ x,W x*((h1Representative (P t) (x+p*(a-s₀))).re)^2)) := by
  dsimp only
  let a := (s : ℝ)+(t : ℝ)
  let ε := fun i : ℕ => (((i : ℝ)+1)⁻¹)
  have hε (i : ℕ) : 0 < ε i := by dsimp [ε]; positivity
  let ρ := fun i => physicalLinearizedHeightMollifier (ε i) (hε i)
  let V := fun i => linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel (ρ i)) a
  let F : C(TimeInterval T,L2) := ⟨fun y => h1ToL2 (P y),h1ToL2.continuous.comp P.continuous⟩
  let f := fun x => (F t x).re
  have hf : MemLp f 2 volume := Complex.reCLM.comp_memLp (F t)
  have hρ (i : ℕ) := physicalLinearizedHeightMollifier_spec (ε i) (hε i)
  have hV (i : ℕ) : MemLp (V i) 2 volume := by
    have hc := hP.regularizedValue_contDiff_four φ hφ s T P₀ P (ρ i) (hρ i).1 t
    obtain ⟨_,_,hi⟩ := hP.regularized_jet_sq_integral φ hφ s T P₀ P (ρ i)
      (hρ i).1 (hρ i).2.1 0
    apply (memLp_two_iff_integrable_sq hc.continuous.aestronglyMeasurable).mpr
    simpa only [iteratedDeriv_zero] using (hi t).1
  have he (η : ℝ) (hη : 0 < η) : ∀ᶠ i in atTop, (∫ x,(V i x-f x)^2) ≤ η^2 := by
    obtain ⟨r,hr,hsmall⟩ := compact_centered_tests F hη
    have hz : Tendsto ε atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    filter_upwards [hz.eventually (gt_mem_nhds hr)] with i hi
    obtain ⟨_,hreal,hpos,hm,hs⟩ := hρ i
    have H := (hsmall (ρ i) (ε i) hi hpos hreal hm hs t).2
    have hVx (x : ℝ) : V i x = (schwartzTestL2 (centeredLinearizedHeightKernel (ρ i) x) (F t)).re :=
      hP.regularizedValue_at φ hφ s T P₀ P _ t x
    simpa only [hVx,f] using H
  have hlim := toLp_of_sq_error volume V f hV hf he
  let v := fun x : ℝ => x+p*(a-s₀)
  have hv : MeasurePreserving v volume volume :=
    measurePreserving_add_right (volume : Measure ℝ) (p*(a-s₀))
  have hf' : MemLp (f ∘ v) 2 volume := hf.comp_measurePreserving hv
  have hV' (i : ℕ) : MemLp (V i ∘ v) 2 volume := (hV i).comp_measurePreserving hv
  have hlim' : Tendsto (fun i => (hV' i).toLp (V i ∘ v)) atTop (𝓝 (hf'.toLp (f ∘ v))) := by
    let hFact : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    exact ((Lp.isometry_compMeasurePreserving (p := (2 : ℝ≥0∞)) hv).continuous.tendsto _).comp hlim
  have H := physical_strong_sq_pairing volume W hW (fun i => V i ∘ v) (f ∘ v) hV' hf' hlim'
  have E : (∫ x,W x*((f ∘ v) x)^2) =
      ∫ x,W x*((h1Representative (P t) (v x)).re)^2 := by
    apply integral_congr_ae
    have h := (h1Representative_ae (P t)).comp_tendsto hv.quasiMeasurePreserving.tendsto_ae
    filter_upwards [h] with x hx
    change W x*((h1ToL2 (P t) (v x)).re)^2 = W x*((h1Representative (P t) (v x)).re)^2
    change h1Representative (P t) (v x) = (h1ToL2 (P t)) (v x) at hx
    rw [hx]
  rw [E] at H
  exact H


end KS.Stability
