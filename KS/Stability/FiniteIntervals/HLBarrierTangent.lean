import KS.Stability.FiniteIntervals.HLTangentRemainder
open Set
namespace KS.Stability
/-- Uniform one-sided tangent estimate at the actual interior time. The
initial square-root contribution is concave, including at the initial endpoint. -/
theorem finite_HL_barrier_tangent {a b A B t s : ℝ} (ht : t∈Ioo a b)
    (hs : s∈Icc a b) (hA : 0≤A) :
    let D := A/Real.sqrt (t-a)+A/Real.sqrt (b-t)+A+B
    finiteProtectedHLBarrier a b A B s-finiteProtectedHLBarrier a b A B t
      ≤ D*(s-t)+(A/Real.sqrt (b-t))/(b-t)*(s-t)^2 := by
  let x := Real.sqrt (t-a)
  let y := Real.sqrt (s-a)
  let u := Real.sqrt (b-t)
  let v := Real.sqrt (b-s)
  have xp : 0<x := Real.sqrt_pos.mpr (sub_pos.mpr ht.1)
  have up : 0<u := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
  have vp : 0≤v := Real.sqrt_nonneg _
  have x₂ : x^2=t-a := Real.sq_sqrt (sub_nonneg.mpr ht.1.le)
  have y₂ : y^2=s-a := Real.sq_sqrt (sub_nonneg.mpr hs.1)
  have u₂ : u^2=b-t := Real.sq_sqrt (sub_nonneg.mpr ht.2.le)
  have v₂ : v^2=b-s := Real.sq_sqrt (sub_nonneg.mpr hs.2)
  have L : 2*(y-x) ≤ (s-t)/x := (le_div_iff₀ xp).mpr (by nlinarith only [sq_nonneg (y-x),x₂,y₂])
  have sq : (u-v)^2*u^2 ≤ (s-t)^2 := by
    have dt : s-t=(u-v)*(u+v) := by nlinarith only [u₂,v₂]
    rw [dt,mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg v,mul_nonneg up.le vp]) (sq_nonneg _)
  have R : 2*(u-v) ≤ (s-t)/u+(s-t)^2/(u*u^2) := by
    have e : s-t=u^2-v^2 := by linarith only [u₂,v₂]
    rw [e] at sq ⊢
    field_simp [up.ne']
    nlinarith only [sq]
  have mL := mul_le_mul_of_nonneg_left L hA
  have mR := mul_le_mul_of_nonneg_left R hA
  change 2*A*(y+Real.sqrt (b-a)-v)+(A+B)*(s-a)-
    (2*A*(x+Real.sqrt (b-a)-u)+(A+B)*(t-a)) ≤
    (A/x+A/u+A+B)*(s-t)+(A/u)/(b-t)*(s-t)^2
  rw [←u₂]
  ring_nf at mL mR ⊢
  linarith only [mL,mR]
end KS.Stability
