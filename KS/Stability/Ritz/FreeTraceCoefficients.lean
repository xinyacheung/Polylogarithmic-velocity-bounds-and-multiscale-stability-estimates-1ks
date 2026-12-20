import KS.Stability.Ritz.TriangleKernel
open Set MeasureTheory
namespace KS.Stability
/-- The scripts' rank and scalar entries for the exact even and odd free
traces, prior to finite truncation or projection. -/
theorem shock_ritz_free_trace_coefficients (V D : ℝ→ℝ) (odd : Bool) {s : ℝ} (sp : 0<s) :
    let j : ℕ:=if odd then 1 else 0
    let e:=fun x : ℝ=>x^j
    let d : ℝ:=if odd then 1 else 0
    ((∫ x,V x*e x*ritzRamp x s ∂ritzHalfMeasure)+
      (∫ x,D x*d*ritzStep x s ∂ritzHalfMeasure)=
        (∫ x in Ici s,V x*x^j*(x-s))+(if odd then ∫ x in Ici s,D x else 0)) ∧
    ((∫ x,V x*(e x)^2 ∂ritzHalfMeasure)+(∫ x,D x*d^2 ∂ritzHalfMeasure)=
      (∫ x in Ioi (0:ℝ),V x*x^(2*j))+(if odd then ∫ x in Ioi (0:ℝ),D x else 0)) := by
  intro j e d
  have tail (f : ℝ→ℝ) : (∫ x,(Ici s).indicator f x ∂ritzHalfMeasure)=∫ x in Ici s,f x:=by
    rw [ritzHalfMeasure,integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
      inter_eq_left.mpr (show Ici s⊆Ioi (0:ℝ) from fun _ h=>sp.trans_le h)]
  have vv : (fun x=>V x*e x*ritzRamp x s)=(Ici s).indicator (fun x=>V x*x^j*(x-s)):=by
    funext x;by_cases h : s≤x
    · simp [ritzRamp,e,sp,h]
    · simp [ritzRamp,e,sp,h]
  have dd : (fun x=>D x*d*ritzStep x s)=(Ici s).indicator (fun x=>D x*d):=by
    funext x;by_cases h : s≤x
    · simp [ritzStep,sp,h]
    · simp [ritzStep,sp,h]
  constructor
  · rw [vv,dd,tail,tail]
    cases odd <;> simp [d]
  · cases odd <;> simp [j,e,d,ritzHalfMeasure]
end KS.Stability