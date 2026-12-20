import KS.Stability.FiniteIntervals.HLBarrierTangent
import KS.Stability.FiniteIntervals.HLRectangleContact
open Set
namespace KS.Stability
/-- A rectangle contact supplies a quadratic support with an explicit
coefficient on its real interior half time-window. -/
theorem finite_HL_contact_support {F : ℝ → ℝ → ℝ} {a b l h C x t y s z A B M : ℝ}
    (ht : t∈Ioo a b) (hs : s∈Ioo a b) (hz : z∈Icc l h)
    (half : b-t≤2*(b-s)) (hA : 0≤A) :
    let I := finiteProtectedHLBarrier a b A B
    let ψ := finiteProtectedHLParabola C b x I
    let m := -(y-x)/(b-t)
    let D := A/Real.sqrt (t-a)+A/Real.sqrt (b-t)+A+B
    let d₂ := (s-t)^2+(z-y)^2
    let aff := F t y+(-(m^2/2)-D)*(s-t)+m*(z-y)
    |m|≤M →
    IsMinOn (fun w : ℝ × ℝ => F w.1 w.2-ψ w.1 w.2) (Ioo a b ×ˢ Icc l h) (t,y) →
    aff-((2*(1+M^2)+A/Real.sqrt (b-t))/(b-t))*d₂ ≤ F s z := by
  intro I ψ m D d₂ aff slope contact
  have P := finite_HL_tangent_remainder C b x t y s z I ht.2 hs.2
  change ψ s z-ψ t y= -(m^2/2)*(s-t)+m*(z-y)-((z-y)-m*(s-t))^2/(2*(b-s))-(I s-I t) at P
  have H := contact (show (s,z)∈Ioo a b ×ˢ Icc l h from ⟨hs,hz⟩)
  change F t y-ψ t y≤F s z-ψ s z at H
  have T := finite_HL_barrier_tangent (A:=A) (B:=B) ht ⟨hs.1.le,hs.2.le⟩ hA
  change I s-I t≤D*(s-t)+(A/Real.sqrt (b-t))/(b-t)*(s-t)^2 at T
  have sqM : m^2≤M^2 := by nlinarith only [sq_abs m,mul_self_le_mul_self (abs_nonneg _) slope]
  have geom : ((z-y)-m*(s-t))^2 ≤ 2*(1+M^2)*d₂ := by
    dsimp only [d₂]
    nlinarith only [sq_nonneg ((z-y)+m*(s-t)),mul_le_mul_of_nonneg_right sqM (sq_nonneg (s-t)),
      sq_nonneg (s-t),mul_nonneg (sq_nonneg M) (sq_nonneg (z-y))]
  have pos := sub_pos.mpr ht.2
  have pay := div_le_div₀ ((sq_nonneg _).trans geom) geom pos half
  have nonneg : 0≤(A/Real.sqrt (b-t))/(b-t) := by positivity
  have bar := mul_le_mul_of_nonneg_left (show (s-t)^2≤d₂ by dsimp [d₂]; linarith only [sq_nonneg (z-y)]) nonneg
  dsimp only [aff]
  rw [add_div,add_mul]
  have rearr : 2*(1+M^2)*d₂/(b-t)=2*(1+M^2)/(b-t)*d₂ := by ring
  rw [rearr] at pay
  linarith only [H,P,T,pay,bar]
end KS.Stability
