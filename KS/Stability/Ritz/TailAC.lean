import KS.Stability.Ritz.TailDerivatives
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
open Set MeasureTheory Filter
namespace KS.Stability
/-- Each true coefficient tail is absolutely continuous up to the origin
on every retained projection interval. -/
theorem shock_ritz_tail_AC (V D : ℝ→ℝ) (cv : Continuous V) (cd : Continuous D)
    (v0 : IntegrableOn V (Ioi 0)) (v1 : IntegrableOn (fun x=>x*V x) (Ioi 0))
    (v2 : IntegrableOn (fun x=>x^2*V x) (Ioi 0)) (d0 : IntegrableOn D (Ioi 0))
    {L : ℝ} (lp : 0≤L) :
    let T0:=fun t=>(∫ x in Ici t,V x*(x-t)^2)+∫ x in Ici t,D x
    let T1:=fun t=>∫ x in Ici t,V x*(x-t)
    let _TV:=fun t=>∫ x in Ici t,V x
    AbsolutelyContinuousOnInterval T0 0 L ∧ AbsolutelyContinuousOnInterval T1 0 L :=by
  intro T0 T1 TV
  let M:=fun (j : ℕ) t=>∫ x in Ici t,x^j*V x
  let N:=fun t=>∫ x in Ici t,D x
  have forms (x : ℝ) (xp : 0≤x) :
      T1 x=M 1 x-x*TV x ∧ T0 x=M 2 x-2*x*M 1 x+x^2*TV x+N x:=by
    have mem : Ioi x⊆Ioi (0:ℝ):=fun _ h=>xp.trans_lt h
    have A:=v0.mono_set mem
    have B:=v1.mono_set mem
    have C:=v2.mono_set mem
    have p : (fun y=>V y*(y-x))=fun y=>y*V y-x*V y:=by funext y;ring
    have q : (fun y=>V y*(y-x)^2)=fun y=>y^2*V y-(2*x)*(y*V y)+x^2*V y:=by funext y;ring
    have IC : Integrable (fun y=>y^2*V y-(2*x)*(y*V y)) (volume.restrict (Ioi x)):=Integrable.sub C (B.const_mul (2*x))
    dsimp only [T1,T0,M,N,TV,pow_one]
    simp only [integral_Ici_eq_integral_Ioi]
    rw [p,q,integral_sub B (A.const_mul x),integral_add IC (A.const_mul (x^2)),
      integral_sub C (B.const_mul (2*x)),integral_const_mul,integral_const_mul,integral_const_mul]
    simp only [pow_one,and_self]

  have tail (F : ℝ→ℝ) (fc : Continuous F) (fi : IntegrableOn F (Ioi 0)) :
      AbsolutelyContinuousOnInterval (fun s=>∫ x in Ici s,F x) 0 L:=by
    let T:=∫ x in Ioi (0:ℝ),F x
    have I:=(fc.intervalIntegrable (0:ℝ) L).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    have Ac : AbsolutelyContinuousOnInterval (fun s=>T-∫ x in (0:ℝ)..s,F x) 0 L:=
      (show AbsolutelyContinuousOnInterval (fun _:ℝ=>T) 0 L from (show ContDiff ℝ 1 (fun _:ℝ=>T) from contDiff_const).contDiffOn.absolutelyContinuousOnInterval).fun_sub I
    apply Ac.congr
    rw [uIcc_of_le lp];intro s hs;dsimp only;rw [integral_Ici_eq_integral_Ioi]
    have h:=intervalIntegral.integral_Ioi_sub_Ioi fi hs.1
    dsimp only [T];linarith only [h]
  have A0:=tail V cv v0
  have A1 : AbsolutelyContinuousOnInterval (M 1) 0 L:=by simpa only [M,pow_one] using tail (fun x:ℝ=>x*V x) (continuous_id.mul cv) v1
  have A2 : AbsolutelyContinuousOnInterval (M 2) 0 L:=tail (fun x:ℝ=>x^2*V x) ((continuous_id.pow 2).mul cv) v2
  have N0:=tail D cd d0
  have X : AbsolutelyContinuousOnInterval (fun s:ℝ=>s) 0 L:=(show ContDiff ℝ 1 (fun s:ℝ=>s) from contDiff_id).contDiffOn.absolutelyContinuousOnInterval
  have X2 : AbsolutelyContinuousOnInterval (fun s:ℝ=>s^2) 0 L:=(show ContDiff ℝ 1 (fun s:ℝ=>s^2) from contDiff_id.pow 2).contDiffOn.absolutelyContinuousOnInterval
  have XX : AbsolutelyContinuousOnInterval (fun s:ℝ=>2*s) 0 L:=(show ContDiff ℝ 1 (fun s:ℝ=>2*s) from contDiff_const.mul contDiff_id).contDiffOn.absolutelyContinuousOnInterval
  constructor
  · apply (((A2.fun_sub (XX.fun_mul A1)).fun_add (X2.fun_mul A0)).fun_add N0).congr
    rw [uIcc_of_le lp];intro x hx;exact (forms x hx.1).2.symm
  · apply (A1.fun_sub (X.fun_mul A0)).congr
    rw [uIcc_of_le lp];intro x hx;exact (forms x hx.1).1.symm
end KS.Stability
