import KS.Stability.Estimates.RealCellOccupation
import KS.Stability.Estimates.UnitFarClocks
open Set MeasureTheory Filter
open scoped BigOperators Function
namespace KS.Stability

/-- Fixed physical observation time. All sharp input blocks are real;
Schur is applied before taking the whole-line operator norm. -/
theorem single_time_real_schur (o W : ℝ) (hW : 0 < W) (U : realL2Space →L[ℝ] L2)
    (K : ℤ → ℤ → ℝ) (N : ℝ) (hN : 0 ≤ N) (hK : ∀ i j, 0 ≤ K i j)
    (hr : ∀ i (J : Finset ℤ), ∑ j ∈ J,K i j ≤ N) (hc : ∀ j (I : Finset ℤ), ∑ i ∈ I,K i j ≤ N) :
    let S := fun j : ℤ => Ico (o+(j:ℝ)*W) (o+((j:ℝ)+1)*W)
    (∀ i j (g : realL2Space), (∀ᵐ x ∂volume, x ∉ S j → g.val x=0) →
      ‖blockProjection (S i) measurableSet_Ico (U g)‖ ≤ K i j*‖g‖) →
    ∀ f : realL2Space, ‖U f‖ ≤ N*‖f‖ := by
  intro S H f
  have he (j : ℤ) (x : ℝ) : x ∈ S j ↔ ⌊(x-o)/W⌋ = j := by
    rw [Int.floor_eq_iff,le_div_iff₀ hW,div_lt_iff₀ hW]
    change _ ≤ x ∧ x < _ ↔ _
    constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith
  have hd : Pairwise (Disjoint on S) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x h₁ h₂ => hij (((he _ x).mp h₁).symm.trans ((he _ x).mp h₂))
  have hcover : (⋃ j,S j) = univ := eq_univ_of_forall fun x => mem_iUnion.mpr ⟨_,(he _ x).mpr rfl⟩
  obtain ⟨g,hg,hSum,hMass⟩ := physical_L2_blocks S (fun _ => measurableSet_Ico) hd hcover f.val
  have realBlock (j : ℤ) : star (g j)=g j := by
    apply (star_eq_self_iff_ae_im_eq_zero _).mpr
    filter_upwards [hg j,(star_eq_self_iff_ae_im_eq_zero f.val).mp f.property] with x hx hi
    by_cases h : x ∈ S j <;> simp [hx,Set.indicator,h,hi]
  let v (j : ℤ) : realL2Space := ⟨g j,realBlock j⟩
  have hv : HasSum v f := by
    apply tendsto_subtype_rng.mpr
    simpa only [HasSum,Submodule.coe_sum,v] using hSum
  let P := fun i => blockProjection (S i) measurableSet_Ico
  let A := fun i (_ : Unit) => (P i).comp U
  have hh := schur_window_occupation A v f hv hMass.summable (fun _ => continuous_of_discreteTopology) K N N hN hN hK hr hc
    (fun i j _ => H i j (v j) (by filter_upwards [hg j] with x hx using fun hy => hx.trans (indicator_of_notMem hy _)))
  obtain ⟨y,hy,_,hOut⟩ := physical_L2_blocks S (fun _ => measurableSet_Ico) hd hcover (U f)
  have heq (i : ℤ) : (P i) (U f)= y i := Lp.ext ((block_projection_ae _ _ _).trans (hy i).symm)
  have h := hh.2
  change (∑' i : ℤ,(⨆ _ : Unit, ‖(P i) (U f)‖)^2) ≤ N*N*(∑' j,‖g j‖^2) at h
  simp only [ciSup_const,heq,hOut.tsum_eq,hMass.tsum_eq] at h
  change ‖U f‖ ≤ N*‖f.val‖
  nlinarith only [h,norm_nonneg (U f),mul_nonneg hN (norm_nonneg f.val)]

end KS.Stability
