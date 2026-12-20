import KS.Stability.SeparatedScales.ReceiverWeakInputs
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

theorem separated_scale_receiver_weak_price {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {c δ V t x : ℝ} (_vp : 0<V) (weak : receiverWeakFlankPoint φ hφ c δ V t x)
    (rp : 0<V^(-1/3+δ)) :
    let q:=physicalTwoFlankWeight φ hφ _ rp (V^(1-c)) (31/25) (5/4)
    let a:=deriv (fun y=> -(Real.log (q t y))/2)
    let U:=physicalKSHeightSlope φ hφ t
    let mat:=deriv U x/2+(deriv (fun s=>q s x) t+U x*deriv (q t) x)/(2*q t x)
    let η:=V^(4/3-(3/10000000000+2/10000000000):ℝ)/512
    4104*(a x)^4+68*(deriv a x)^2+mat≤η/4 := by
  intro q a U mat η
  let Z:=V^(4/3-(3/10000000000+2/10000000000):ℝ)
  obtain ⟨sp,_,time⟩:=weak rp
  change 146*(a x)^4+36*(deriv a x)^2≤Z/65536 at sp
  change |mat|≤Z/65536 at time
  change _≤Z/512/4
  linarith only [sp,(le_abs_self mat).trans time,pow_nonneg (sq_nonneg (a x)) 2,sq_nonneg (deriv a x)]

end KS.Stability
