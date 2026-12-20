import KS.Stability.Ritz.ModeLedgerParitySplit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
open Set MeasureTheory Filter
open scoped Topology
namespace KS.Stability.RitzModeLedger

theorem ac_reflect (f:ℝ→ℝ) (ac:∀ a b,AbsolutelyContinuousOnInterval f a b) (a b:ℝ) :
    AbsolutelyContinuousOnInterval (fun t=>f (-t)) a b := by
  have I := (ac (-a) (-b)).intervalIntegrable_deriv
  have J : IntervalIntegrable (fun x=>deriv f (-x)) volume a b := by
    simpa using (IntervalIntegrable.iff_comp_neg (a:= -a) (b:= -b)).mp I
  have K:=J.absolutelyContinuousOnInterval_intervalIntegral (c:=a) (by simp)
  have C : AbsolutelyContinuousOnInterval (fun _:ℝ=>f (-a)) a b:= (LipschitzWith.const (f (-a))).lipschitzOnWith.absolutelyContinuousOnInterval
  apply (C.sub K).congr
  intro x _
  change f (-a)-(∫ t in a..x,deriv f (-t))=f (-x)
  rw [intervalIntegral.integral_comp_neg,(ac (-x) (-a)).integral_deriv_eq_sub]
  ring

theorem ac_continuous (f:ℝ→ℝ) (ac:∀ a b,AbsolutelyContinuousOnInterval f a b) : Continuous f := by
  apply continuous_iff_continuousAt.mpr;intro x
  have H := (ac (x-1) (x+1)).continuousOn
  rw [uIcc_of_le (by linarith)] at H
  exact (H x ⟨by linarith,by linarith⟩).continuousAt (Icc_mem_nhds (by linarith) (by linarith))

theorem ac_first_derivative (f:ℝ→ℝ) (ac:∀ a b,AbsolutelyContinuousOnInterval f a b)
    (ad:∀ a b,AbsolutelyContinuousOnInterval (deriv f) a b) (x:ℝ) :
    HasDerivAt f (deriv f x) x := by
  have rep : (fun t=>f 0+(∫ s in 0..t,deriv f s))=f := by
    funext t;rw [(ac 0 t).integral_deriv_eq_sub];ring
  have H := ((ac_continuous _ ad).integral_hasStrictDerivAt 0 x).hasDerivAt.const_add (f 0)
  rw [rep] at H;exact H

theorem ac_ae_deriv (f:ℝ→ℝ) (ac:∀ a b,AbsolutelyContinuousOnInterval f a b) :
    ∀ᵐ x:ℝ,DifferentiableAt ℝ f x := by
  have H : ∀ᵐ x:ℝ,∀ n:ℕ,x∈uIcc (-(n:ℝ)) n → DifferentiableAt ℝ f x :=
    ae_all_iff.mpr (fun n=>(ac (-(n:ℝ)) n).ae_differentiableAt)
  filter_upwards [H] with x hx
  obtain ⟨n,hn⟩:=exists_nat_ge |x|
  have z : 0≤(n:ℝ):=by positivity
  have nz : -(n:ℝ)≤n := by linarith
  exact hx n (by rw [uIcc_of_le nz];exact ⟨by linarith only [hn,neg_le_abs x],(le_abs_self x).trans hn⟩)

end KS.Stability.RitzModeLedger
