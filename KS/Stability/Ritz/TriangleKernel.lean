import KS.Stability.Ritz.HalflineJets
open Set MeasureTheory
namespace KS.Stability
/-- The upper triangle of the continuous curvature kernel is precisely
T0(t)+(t-s)T1(t); the diagonal is included. -/
theorem shock_ritz_triangle_kernel (V D : ℝ→ℝ) {s t : ℝ} (sp : 0<s) (st : s≤t)
    (second : IntegrableOn (fun x=>V x*(x-t)^2) (Ici t))
    (first : IntegrableOn (fun x=>V x*(x-t)) (Ici t)) :
    let T0:=(∫ x in Ici t,V x*(x-t)^2)+∫ x in Ici t,D x
    let T1:=∫ x in Ici t,V x*(x-t)
    (∫ x,V x*ritzRamp x s*ritzRamp x t ∂ritzHalfMeasure)+
      (∫ x,D x*ritzStep x s*ritzStep x t ∂ritzHalfMeasure)=T0+(t-s)*T1 := by
  intro T0 T1
  have tp:=sp.trans_le st
  have tail (f : ℝ→ℝ) : (∫ x,(Ici t).indicator f x ∂ritzHalfMeasure)=∫ x in Ici t,f x:=by
    rw [ritzHalfMeasure,integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
      inter_eq_left.mpr (show Ici t⊆Ioi (0:ℝ) from fun _ h=>tp.trans_le h)]
  have vv : (fun x=>V x*ritzRamp x s*ritzRamp x t)=
      (Ici t).indicator (fun x=>V x*(x-t)^2+(t-s)*(V x*(x-t))):=by
    funext x
    by_cases h : t≤x
    · simp only [ritzRamp,indicator_of_mem (show s∈Ioc 0 x from ⟨sp,st.trans h⟩),
        indicator_of_mem (show t∈Ioc 0 x from ⟨tp,h⟩),indicator_of_mem (show x∈Ici t from h)];ring
    · simp only [ritzRamp,indicator_of_notMem (show t∉Ioc 0 x from fun m=>h m.2),mul_zero,indicator_of_notMem (show x∉Ici t from h)]
  have dd : (fun x=>D x*ritzStep x s*ritzStep x t)=(Ici t).indicator D:=by
    funext x
    by_cases h : t≤x
    · simp only [ritzStep,indicator_of_mem (show s∈Ioc 0 x from ⟨sp,st.trans h⟩),
        indicator_of_mem (show t∈Ioc 0 x from ⟨tp,h⟩),indicator_of_mem (show x∈Ici t from h),mul_one]
    · simp only [ritzStep,indicator_of_notMem (show t∉Ioc 0 x from fun m=>h m.2),mul_zero,indicator_of_notMem (show x∉Ici t from h)]
  rw [vv,dd,tail,tail,integral_add second (first.const_mul _),integral_const_mul]
  dsimp only [T0,T1];ring
end KS.Stability