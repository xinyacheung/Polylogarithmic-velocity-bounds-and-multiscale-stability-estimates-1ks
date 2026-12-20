import KS.Stability.PhysicalSpace.L2Flow
import KS.Stability.PhysicalSpace.WindowSchur

open Set Filter MeasureTheory
open scoped BigOperators Function Topology NNReal
namespace KS.Stability

/-- All input blocks stay in the domain of the true real L² propagation.
The time of the maximum can vary independently from cell to cell. -/
theorem real_cell_occupation {ι : Type*} [Countable ι] {T : ℝ≥0}
    (S : ι → Set ℝ) (hm : ∀ i, MeasurableSet (S i)) (hd : Pairwise (Disjoint on S))
    (hcover : (⋃ i, S i) = univ) (U : realL2Space →L[ℝ] C(TimeInterval T,L2))
    (f : realL2Space) (K : ι → ι → ℝ) (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hK : ∀ i j, 0 ≤ K i j) (hr : ∀ i (J : Finset ι), ∑ j ∈ J, K i j ≤ R)
    (hc : ∀ j (I : Finset ι), ∑ i ∈ I, K i j ≤ C)
    (hprop : ∀ i j t (g : realL2Space), (∀ᵐ x ∂volume, x ∉ S j → g.val x = 0) →
      ‖blockProjection (S i) (hm i) (U g t)‖ ≤ K i j*‖g‖) :
    let m := fun i => ⨆ t, ‖blockProjection (S i) (hm i) (U f t)‖
    Summable (fun i => (m i)^2) ∧ (∑' i, (m i)^2) ≤ R*C*‖f‖^2 := by
  obtain ⟨g,hg,hSum,hMass⟩ := physical_L2_blocks S hm hd hcover f.val
  have realBlock (j : ι) : star (g j) = g j := by
    apply (star_eq_self_iff_ae_im_eq_zero _).mpr
    filter_upwards [hg j,(star_eq_self_iff_ae_im_eq_zero f.val).mp f.property] with x hx hi
    by_cases h : x ∈ S j <;> simp [hx,Set.indicator,h,hi]
  let v (j : ι) : realL2Space := ⟨g j,realBlock j⟩
  have hv : HasSum v f := by
    apply tendsto_subtype_rng.mpr
    simpa only [HasSum,Submodule.coe_sum,v] using hSum
  let V := fun i t => (blockProjection (S i) (hm i)).comp ((ContinuousMap.evalCLM ℝ t).comp U)
  have H := schur_window_occupation V v f hv hMass.summable
    (fun i => ((blockProjection (S i) (hm i)).continuous.comp (U f).continuous).norm)
    K R C hR hC hK hr hc (fun i j t => hprop i j t (v j) (by
      filter_upwards [hg j] with x hx
      exact fun ha => hx.trans (Set.indicator_of_notMem ha _)))
  change _ ∧ _ ≤ R*C*(∑' j, ‖g j‖^2) at H
  rwa [hMass.tsum_eq] at H

end KS.Stability