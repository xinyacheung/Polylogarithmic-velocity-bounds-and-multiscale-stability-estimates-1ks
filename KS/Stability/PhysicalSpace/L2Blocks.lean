import KS.Fourier.L2Multiplier
import Mathlib.MeasureTheory.Integral.Bochner.Set

open Set Filter MeasureTheory
open scoped BigOperators Topology Function
namespace KS.Stability

/-- Decompose the actual physical L² datum by a measurable countable
partition. The energy identity and strong unconditional reconstruction
are both supplied to the window Schur estimate. -/
theorem physical_L2_blocks {ι : Type*} [Countable ι] (S : ι → Set ℝ)
    (hm : ∀ i, MeasurableSet (S i)) (hd : Pairwise (Disjoint on S))
    (hU : (⋃ i, S i) = univ) (f : L2) :
    ∃ u : ι → L2, (∀ i, (u i : ℝ → ℂ) =ᵐ[volume] (S i).indicator (f : ℝ → ℂ)) ∧
      HasSum u f ∧ HasSum (fun i => ‖u i‖^2) (‖f‖^2) := by
  classical
  let u := fun i => ((Lp.memLp f).indicator (hm i).nullMeasurableSet).toLp ((S i).indicator (f : ℝ → ℂ))
  have he (i) : (u i : ℝ → ℂ) =ᵐ[volume] (S i).indicator (f : ℝ → ℂ) := MemLp.coeFn_toLp _
  let m := fun x => ‖f x‖^2
  have hi : Integrable m := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hn (i) : ‖u i‖^2 = ∫ x in S i, m x := by
    rw [l2_norm_sq_eq_integral,← integral_indicator (hm i)]
    apply integral_congr_ae
    filter_upwards [he i] with x hx
    by_cases h : x ∈ S i <;> simp [hx,Set.indicator,m,h]
  have HS : HasSum (fun i => ‖u i‖^2) (‖f‖^2) := by
    simp_rw [hn]
    simpa only [hU,setIntegral_univ,l2_norm_sq_eq_integral,m] using
      (hasSum_integral_iUnion (μ := volume) hm hd hi.integrableOn)
  refine ⟨u,he,?_,HS⟩
  have hdiff (J : Finset ι) : ‖(∑ j ∈ J, u j)-f‖^2 = ‖f‖^2-∑ j ∈ J, ‖u j‖^2 := by
    let B := ⋃ j ∈ J, S j
    have hB : MeasurableSet B := Finset.measurableSet_biUnion _ (fun j _ => hm j)
    have hMass := integral_add_compl hB hi
    have hfin : (∫ x in B, m x) = ∑ j ∈ J, ‖u j‖^2 := by
      simp_rw [hn]
      exact integral_biUnion_finset J (fun j _ => hm j) (fun _ _ _ _ hij => hd hij) (fun _ _ => hi.integrableOn)
    have hh : ‖(∑ j ∈ J,u j)-f‖^2 = ∫ x in Bᶜ, m x := by
      rw [l2_norm_sq_eq_integral,← integral_indicator hB.compl]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (∑ j ∈ J,u j) f,Lp.coeFn_finsetSum J u,ae_all_iff.mpr he] with x hx hx' hx''
      simp only [hx,Pi.sub_apply,hx',Finset.sum_apply]
      by_cases h : x ∈ B
      · obtain ⟨j,hj,hxj⟩ := Set.mem_iUnion₂.mp h
        have hsum : (∑ j ∈ J, u j x) = f x := by
          rw [Finset.sum_eq_single_of_mem j hj]
          · rw [hx'' j,Set.indicator_of_mem hxj]
          · intro i _ hij
            exact (hx'' i).trans (Set.indicator_of_notMem (fun hi => Set.disjoint_left.mp (hd hij) hi hxj) _)
        simp [hsum,h,Set.indicator]
      · have hsum : (∑ j ∈ J, u j x) = 0 := Finset.sum_eq_zero fun j hj =>
          (hx'' j).trans (Set.indicator_of_notMem (fun hxj => h (Set.mem_iUnion₂.mpr ⟨j,hj,hxj⟩)) _)
        simp [hsum,h,Set.indicator,m]
    rw [hh,l2_norm_sq_eq_integral f,← hfin]
    linarith
  have hlim : Tendsto (fun J : Finset ι => ‖(∑ j ∈ J,u j)-f‖^2) atTop (𝓝 0) := by
    simp_rw [hdiff]
    have hmass : Tendsto (fun J : Finset ι => ∑ j ∈ J, ‖u j‖^2) atTop (𝓝 (‖f‖^2)) := HS
    have H := (tendsto_const_nhds (x := ‖f‖^2)).sub hmass
    rw [sub_self] at H
    exact H
  change Tendsto (fun J : Finset ι => ∑ j ∈ J, u j) atTop (𝓝 f)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have H := (Real.continuous_sqrt.continuousAt.tendsto.comp hlim)
  change Tendsto (fun J : Finset ι => Real.sqrt (‖(∑ j ∈ J,u j)-f‖^2)) atTop (𝓝 (Real.sqrt 0)) at H
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using H

end KS.Stability
