import KS.Stability.SeparatedScales.ReceiverFrozenMinimizer
open Set MeasureTheory
namespace KS.Stability

/-- The measured physical curvature kernel involves only the first two
spatial jets of the moving cutoff, the solution and the fixed waveform.
No phase derivative occurs, even when the phase is selected measurably. -/
theorem separated_scale_receiver_second_jet {U η Φ : ℝ→ℝ}
    (cU:ContDiff ℝ 2 U) (cη:ContDiff ℝ 2 η) (cΦ:ContDiff ℝ 2 Φ)
    (r z m A k q x:ℝ) :
    let a:=fun x=>(x-z)/r
    let b:=fun x=>k*(x-q)
    let W:=fun x=>η (a x)*(U x-(m+A*Φ (b x)))
    deriv (deriv W) x=
      r⁻¹^2*deriv (deriv η) (a x)*(U x-(m+A*Φ (b x)))+
      2*r⁻¹*deriv η (a x)*(deriv U x-A*k*deriv Φ (b x))+
      η (a x)*(deriv (deriv U) x-A*k^2*deriv (deriv Φ) (b x)) := by
  intro a b W
  let V:=fun x=>U x-(m+A*Φ (b x))
  have da(y:ℝ):HasDerivAt a r⁻¹ y:=by simpa only [a,id_eq,one_div] using (((hasDerivAt_id y).sub_const z).div_const r)
  have db(y:ℝ):HasDerivAt b k y:=by simpa only [b,id_eq,mul_one] using (((hasDerivAt_id y).sub_const q).const_mul k)
  have hη(y:ℝ):HasDerivAt (fun x=>η (a x)) (deriv η (a y)*r⁻¹) y:=((cη.differentiable (by decide) _).hasDerivAt.comp y (da y))
  have hΦ(y:ℝ):HasDerivAt (fun x=>Φ (b x)) (deriv Φ (b y)*k) y:=((cΦ.differentiable (by decide) _).hasDerivAt.comp y (db y))
  have hV(y:ℝ):HasDerivAt V (deriv U y-A*(deriv Φ (b y)*k)) y:=
    ((cU.differentiable (by decide) y).hasDerivAt.sub (((hΦ y).const_mul A).const_add m))
  have eq:deriv W=fun y=>deriv η (a y)*r⁻¹*V y+η (a y)*(deriv U y-A*(deriv Φ (b y)*k)):=by
    funext y
    exact ((hη y).mul (hV y)).deriv
  have cη1:ContDiff ℝ 1 (deriv η):=cη.deriv'
  have cΦ1:ContDiff ℝ 1 (deriv Φ):=cΦ.deriv'
  have cU1:ContDiff ℝ 1 (deriv U):=cU.deriv'
  have hη1:=((cη1.differentiable (by decide) (a x)).hasDerivAt.comp x (da x)).mul_const r⁻¹
  have hΦ1:=((cΦ1.differentiable (by decide) (b x)).hasDerivAt.comp x (db x)).mul_const k
  have hV1:=(cU1.differentiable (by decide) x).hasDerivAt.sub (hΦ1.const_mul A)
  rw [eq]
  have result:=((hη1.mul (hV x)).add ((hη x).mul hV1)).deriv
  change deriv (fun y=>deriv η (a y)*r⁻¹*V y+η (a y)*(deriv U y-A*(deriv Φ (b y)*k))) x=_ at result
  rw [result];dsimp only [V,Function.comp_apply,Pi.sub_apply];ring

end KS.Stability

