import KS.Stability.Reverse.JointCoreDistanceTraces
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace KS.Stability

/-- A uniform scaled-coefficient matching error costs at most 17 H^4 times
the physical curvature and the two dimensional reference traces. -/
theorem reverse_joint_uniform_core_defect (F : ℝ → ℝ) (k H ξ : ℝ) (kp : 0<k) (hh : 1≤H) :
    let l := ξ-H/k
    let u := ξ+H/k
    AbsolutelyContinuousOnInterval F l u → AbsolutelyContinuousOnInterval (deriv F) l u →
    IntervalIntegrable (fun x => (deriv (deriv F) x)^2) volume l u →
    let E := ∫ x in l..u,(deriv (deriv F) x)^2
    E+(∫ x in l..u,k^4*(F x)^2+k^2*(deriv F x)^2)≤17*H^4*(k^3*(F ξ)^2+k*(deriv F ξ)^2+E) := by
  intro l u af ad iq E
  let N := k^3*(F ξ)^2+k*(deriv F ξ)^2+E
  have Hk : 0≤H/k := div_nonneg (zero_le_one.trans hh) kp.le
  have hξ : ξ∈Icc l u := ⟨sub_le_self ξ Hk,le_add_of_nonneg_right Hk⟩
  have lu := hξ.1.trans hξ.2
  have ep : 0≤E := intervalIntegral.integral_nonneg lu (fun _ _ => sq_nonneg _)
  have np : 0≤N := by dsimp only [N]; positivity
  have H₃ : 1≤H^3 := one_le_pow₀ hh
  have H₄ : 1≤H^4 := one_le_pow₀ hh
  have P (x : ℝ) (hx : x∈Icc l u) : k^4*(F x)^2+k^2*(deriv F x)^2≤8*k*H^3*N := by
    let r := |x-ξ|
    have rp : 0≤r := abs_nonneg _
    have rk : k*r≤H := by
      rw [mul_comm]
      apply (le_div_iff₀ kp).mp
      apply abs_le.mpr
      exact ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    have r₁ : k*r≤H^3 := rk.trans (by simpa only [pow_one] using (pow_le_pow_right₀ hh (by decide : 1≤3)))
    have r₂ : (k*r)^2≤H^3 := (pow_le_pow_left₀ (mul_nonneg kp.le rp) rk 2).trans (pow_le_pow_right₀ hh (by decide))
    have r₃ : (k*r)^3≤H^3 := pow_le_pow_left₀ (mul_nonneg kp.le rp) rk 3
    have Q := reverse_joint_core_distance_traces F hξ af ad iq x hx
    change (deriv F x)^2≤2*(deriv F ξ)^2+2*r*E ∧ (F x)^2≤3*(F ξ)^2+6*r^2*(deriv F ξ)^2+6*r^3*E at Q
    dsimp only [N]
    have v₀ := mul_le_mul_of_nonneg_right H₃ (show 0≤k^4*(F ξ)^2 by positivity)
    have v₁ := mul_le_mul_of_nonneg_right H₃ (show 0≤k^2*(deriv F ξ)^2 by positivity)
    have v₂ := mul_le_mul_of_nonneg_right r₂ (show 0≤k^2*(deriv F ξ)^2 by positivity)
    have v₃ := mul_le_mul_of_nonneg_right r₃ (show 0≤k*E by positivity)
    have v₄ := mul_le_mul_of_nonneg_right r₁ (show 0≤k*E by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left Q.1 (sq_nonneg k),mul_le_mul_of_nonneg_left Q.2 (pow_nonneg kp.le 4),
      v₀,v₁,v₂,v₃,v₄,show 0≤H^3*k^4*(F ξ)^2 by positivity]
  have ci : ContinuousOn (fun x => k^4*(F x)^2+k^2*(deriv F x)^2) (uIcc l u) :=
    (continuousOn_const.mul (af.continuousOn.pow 2)).add (continuousOn_const.mul (ad.continuousOn.pow 2))
  have I := intervalIntegral.integral_mono_on lu (ci.intervalIntegrable (μ:=volume)) (intervalIntegrable_const (c:=8*k*H^3*N)) P
  rw [intervalIntegral.integral_const,smul_eq_mul] at I
  have len : (u-l)*(8*k*H^3*N)=16*H^4*N := by dsimp only [l,u]; field_simp; ring
  rw [len] at I
  have en : E≤N := by dsimp only [N]; linarith only [show 0≤k^3*(F ξ)^2 by positivity,show 0≤k*(deriv F ξ)^2 by positivity]
  change _≤17*H^4*N
  nlinarith only [I,en,mul_le_mul_of_nonneg_right H₄ np]
end KS.Stability
