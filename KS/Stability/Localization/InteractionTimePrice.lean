import KS.Stability.Localization.InteractionCurrent
namespace KS.Stability
/-- Pointwise Young payment for all noncubic time prices after the local
increment identity. The constants are independent of scale and cap. -/
theorem local_interaction_time_price {s b e H C : ℝ} (sp : 0≤s) (ep : 0≤e)
    (cp : 0≤C) (jet : H^2≤C*(s+b^2)) :
    H^2*s+b*H*s+b^2*s+e*H^2+e*b*H+s^2≤
      (10+10*C)*(s^2+b^4+e^2) := by
  let Q := s^2+b^4+e^2
  have B : b^2*s≤Q := by dsimp [Q]; nlinarith only [sq_nonneg (b^2-s),sq_nonneg s,sq_nonneg e,sq_nonneg (b^2)]
  have E : e*s≤Q := by dsimp [Q]; nlinarith only [sq_nonneg (e-s),sq_nonneg s,sq_nonneg e,sq_nonneg (b^2)]
  have EB : e*b^2≤Q := by dsimp [Q]; nlinarith only [sq_nonneg (e-b^2),sq_nonneg s,sq_nonneg e,sq_nonneg (b^2)]
  have sb : s^2≤Q := by dsimp [Q]; nlinarith only [sq_nonneg (b^2),sq_nonneg e]
  have bb : b^4≤Q := by dsimp [Q]; nlinarith only [sq_nonneg s,sq_nonneg e]
  have Hs := mul_le_mul_of_nonneg_right jet sp
  have Hb := mul_le_mul_of_nonneg_right jet (sq_nonneg b)
  have He := mul_le_mul_of_nonneg_left jet ep
  have p := mul_nonneg ep (sq_nonneg (b-H))
  change _≤(10+10*C)*Q
  nlinarith only [Hs,Hb,He,p,sq_nonneg (b*H-s),B,EB,sb,
    mul_le_mul_of_nonneg_left B cp,mul_le_mul_of_nonneg_left E cp,mul_le_mul_of_nonneg_left EB cp,
    mul_le_mul_of_nonneg_left bb cp,mul_le_mul_of_nonneg_left sb cp,show 0≤Q by dsimp [Q]; positivity,
    mul_nonneg cp (show 0≤Q by dsimp [Q]; positivity)]
/-- In a parent of hyperbolic history B^(3/2), the time-only residual
costs are uniformly bounded. -/
theorem local_interaction_history_price {T b e : ℝ} (_hT : 0≤T) (hb : T*b^4≤1) (he : T*e^2≤1) :
    T*(b^4+e^2)≤2 := by nlinarith only [hb,he]
end KS.Stability
