import KS.Stability.Ritz.IndicatorBasis
open Set MeasureTheory
namespace KS.Stability
theorem shock_ritz_kernel_continuous (T0 T1:ℝ→ℝ) (t0:Continuous T0) (t1:Continuous T1):
    Continuous (fun z:ℝ×ℝ=>shockRitzKernel T0 T1 z.1 z.2):=by
  have eq : (fun z:ℝ×ℝ=>shockRitzKernel T0 T1 z.1 z.2)=fun z=>T0 (max z.1 z.2)+|z.1-z.2| *T1 (max z.1 z.2):=by
    funext z;by_cases m:z.1≤z.2
    · simp [shockRitzKernel,m,abs_of_nonpos (sub_nonpos.mpr m)]
    · simp [shockRitzKernel,m,max_eq_left (le_of_not_ge m),abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge m))]
  rw [eq];fun_prop
/-- Each kernel and rank entry is integrable on the full half-line
product after multiplication by the actual two normalized indicators. -/
theorem shock_ritz_basis_integrability (K:ℝ×ℝ→ℝ) (r:ℝ→ℝ) (kc:Continuous K) (rc:Continuous r)
    {a b h:ℝ} (ap:0≤a) (bp:0≤b) :
    let μ:=ritzHalfMeasure
    Integrable (fun z:ℝ×ℝ=>K z*shockRitzBasis a h z.1*shockRitzBasis b h z.2) (μ.prod μ) ∧
    Integrable (fun s=>r s*shockRitzBasis a h s) μ:=by
  intro μ
  let A:=Ioc a (a+h);let B:=Ioc b (b+h)
  have cut (c:ℝ) (cp:0≤c) : μ.restrict (Ioc c (c+h))=shockRitzCellMeasure c h:=by
    dsimp only [μ,ritzHalfMeasure,shockRitzCellMeasure]
    rw [Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr (show Ioc c (c+h)⊆Ioi 0 from fun _ z=>cp.trans_lt z.1)]
  have ok:IntegrableOn K (A×ˢB) (μ.prod μ):=by
    dsimp only [A,B,IntegrableOn];rw [←Measure.prod_restrict,cut a ap,cut b bp];exact shock_ritz_cell_product_integrable kc
  have orr:IntegrableOn r A μ:=by
    dsimp only [A,IntegrableOn];rw [cut a ap]
    exact (rc.continuousOn.integrableOn_compact (μ:=volume) isCompact_Icc).mono_set Ioc_subset_Icc_self
  let c:=1/Real.sqrt h
  have f : (fun z:ℝ×ℝ=>K z*shockRitzBasis a h z.1*shockRitzBasis b h z.2)=(A×ˢB).indicator (fun z=>K z*c*c):=by
    funext z;by_cases i:z.1∈A <;> by_cases j:z.2∈B
    all_goals simp [shockRitzBasis,A,B,c] at i j ⊢
    all_goals simp_all
  have g : (fun s=>r s*shockRitzBasis a h s)=A.indicator (fun s=>r s*c):=by
    funext s;by_cases i:s∈A <;> simp [shockRitzBasis,A,c] at i ⊢ <;> simp_all
  rw [f,g,integrable_indicator_iff (measurableSet_Ioc.prod measurableSet_Ioc),integrable_indicator_iff measurableSet_Ioc]
  exact ⟨(ok.mul_const c).mul_const c,orr.mul_const c⟩
end KS.Stability
