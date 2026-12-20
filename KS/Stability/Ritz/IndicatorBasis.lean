import KS.Stability.Ritz.CellIntegralTools
open Set MeasureTheory
namespace KS.Stability
noncomputable def shockRitzBasis (a h:ℝ):ℝ→ℝ:=(Ioc a (a+h)).indicator (fun _=>1/Real.sqrt h)
private theorem half_cell (a h:ℝ) (ap:0≤a) : ritzHalfMeasure.restrict (Ioc a (a+h))=shockRitzCellMeasure a h:=by
  dsimp only [ritzHalfMeasure,shockRitzCellMeasure]
  rw [Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr (show Ioc a (a+h)⊆Ioi 0 from fun _ z=>ap.trans_lt z.1)]
/-- The basis functions are actual normalized indicators in the positive
half-line measure. The identities hold even before using kernel smoothness. -/
theorem shock_ritz_indicator_basis {a b h:ℝ} (ap:0≤a) (bp:0≤b) (hp:0<h)
    (K:ℝ×ℝ→ℝ) (r:ℝ→ℝ) :
    let μ:=ritzHalfMeasure
    (∫ z:ℝ×ℝ,K z*shockRitzBasis a h z.1*shockRitzBasis b h z.2 ∂μ.prod μ)=
      (∫ z,K z ∂(shockRitzCellMeasure a h).prod (shockRitzCellMeasure b h))/h ∧
    (∫ s,r s*shockRitzBasis a h s ∂μ)=(∫ u in (0:ℝ)..h,r (a+u))/Real.sqrt h:=by
  intro μ
  let A:=Ioc a (a+h);let B:=Ioc b (b+h)
  have f : (fun z:ℝ×ℝ=>K z*shockRitzBasis a h z.1*shockRitzBasis b h z.2)=(A×ˢB).indicator (fun z=>K z/h):=by
    funext z;by_cases i:z.1∈A <;> by_cases j:z.2∈B
    · have ij:z∈A×ˢB:=⟨i,j⟩
      change K z*(A.indicator (fun _=>1/Real.sqrt h) z.1)*(B.indicator (fun _=>1/Real.sqrt h) z.2)=_
      rw [indicator_of_mem i,indicator_of_mem j,indicator_of_mem ij]
      calc
        _ = K z*((1/Real.sqrt h)^2):=by ring
        _ = K z/h:=by rw [div_pow,one_pow,Real.sq_sqrt hp.le];ring
    · have ij:z∉A×ˢB:=fun m=>j m.2
      change K z*(A.indicator (fun _=>1/Real.sqrt h) z.1)*(B.indicator (fun _=>1/Real.sqrt h) z.2)=_
      rw [indicator_of_notMem j,indicator_of_notMem ij,mul_zero]
    · have ij:z∉A×ˢB:=fun m=>i m.1
      change K z*(A.indicator (fun _=>1/Real.sqrt h) z.1)*(B.indicator (fun _=>1/Real.sqrt h) z.2)=_
      rw [indicator_of_notMem i,indicator_of_notMem ij,mul_zero,zero_mul]
    · have ij:z∉A×ˢB:=fun m=>i m.1
      change K z*(A.indicator (fun _=>1/Real.sqrt h) z.1)*(B.indicator (fun _=>1/Real.sqrt h) z.2)=_
      rw [indicator_of_notMem i,indicator_of_notMem ij,mul_zero,zero_mul]
  have rank : (fun s=>r s*shockRitzBasis a h s)=A.indicator (fun s=>r s/Real.sqrt h):=by
    funext s;by_cases i:s∈A
    · change r s*(A.indicator (fun _=>1/Real.sqrt h) s)=_;rw [indicator_of_mem i,indicator_of_mem i];ring
    · simp [shockRitzBasis,show s∉Ioc a (a+h) from i,A]
  constructor
  · rw [f,integral_indicator (measurableSet_Ioc.prod measurableSet_Ioc),←Measure.prod_restrict,
      half_cell a h ap,half_cell b h bp,integral_div]
  · rw [rank,integral_indicator measurableSet_Ioc,half_cell a h ap,integral_div,shockRitzCellMeasure,
      ←intervalIntegral.integral_of_le (by linarith : a≤a+h),shock_ritz_cell_shift]
end KS.Stability
