import KS.Stability.Ritz.FiniteBlockSplit
open Set MeasureTheory Filter
namespace KS.Stability
/-- On the retained rectangle all block products are real integrable
functions when both tested curvatures are L². -/
theorem shock_ritz_finite_block_data (K:ℝ×ℝ→ℝ) (b P g:ℝ→ℝ) (kc:Continuous K)
    (sym:∀ s t,K (s,t)=K (t,s)) (a h c:ℝ) :
    let μ:=shockRitzCellMeasure a h
    let H:=fun f:ℝ→ℝ=>(∫ z:ℝ×ℝ,K z*f z.1*f z.2 ∂μ.prod μ)-(∫ x,b x*f x ∂μ)^2/c
    MemLp b 2 μ → MemLp P 2 μ → MemLp g 2 μ →
    H (fun x=>P x+g x)=H P+H g+2*((∫ t,P t*(∫ s,K (s,t)*g s ∂μ) ∂μ)-(∫ s,b s*g s ∂μ)*(∫ s,b s*P s ∂μ)/c):=by
  intro μ H bm pm gm
  let I:=Icc a (a+h)
  obtain ⟨C,cap⟩:=(isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (s:=I×ˢI) kc.continuousOn
  have good : ∀ᵐ z:ℝ×ℝ ∂μ.prod μ,z.1∈I ∧ z.2∈I:=by
    apply (Measure.ae_prod_iff_ae_ae ((measurable_fst measurableSet_Icc).inter (measurable_snd measurableSet_Icc))).mpr
    have Hgood : ∀ᵐ x ∂μ,x∈I:=(ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=a) (b:=a+h))).mono (fun x hx=>Ioc_subset_Icc_self hx)
    filter_upwards [Hgood] with s hs;filter_upwards [Hgood] with t ht;exact ⟨hs,ht⟩
  have each (f q:ℝ→ℝ) (fm:MemLp f 2 μ) (qm:MemLp q 2 μ):Integrable (fun z:ℝ×ℝ=>K z*f z.1*q z.2) (μ.prod μ):=by
    have ij:Integrable (fun z:ℝ×ℝ=>f z.1*q z.2) (μ.prod μ):=(fm.integrable (by norm_num)).mul_prod (qm.integrable (by norm_num))
    apply (ij.norm.const_mul C).mono' ((kc.aestronglyMeasurable.mul fm.aestronglyMeasurable.comp_fst).mul qm.aestronglyMeasurable.comp_snd)
    filter_upwards [good] with z hz
    change ‖K z*f z.1*q z.2‖≤C*‖f z.1*q z.2‖
    rw [mul_assoc,norm_mul]
    exact mul_le_mul_of_nonneg_right (cap z hz) (norm_nonneg _)
  exact shock_ritz_finite_block_split μ K b P g c sym (memLp_one_iff_integrable.mp (bm.fun_mul (r:=1) pm))
    (memLp_one_iff_integrable.mp (bm.fun_mul (r:=1) gm)) (each _ _ pm pm) (each _ _ gm gm) (each _ _ gm pm)
end KS.Stability