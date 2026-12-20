import KS.Stability.Reverse.JointCoreDistanceTraces
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace KS.Stability

/-- Only the zeroth and distance-weighted moments enter; enlarging the
comparison core does not multiply either free trace by its whole length. -/
theorem reverse_joint_core_moment_price (P U V : ℝ → ℝ) {l u ξ : ℝ}
    (hξ : ξ∈Icc l u) (hP : AbsolutelyContinuousOnInterval P l u)
    (hD : AbsolutelyContinuousOnInterval (deriv P) l u)
    (hQ : IntervalIntegrable (fun x => (deriv (deriv P) x)^2) volume l u)
    (ui : IntervalIntegrable U volume l u) (vi : IntervalIntegrable V volume l u)
    (pos : ∀ x∈Icc l u,0≤U x ∧ 0≤V x) :
    let E := ∫ x in l..u,(deriv (deriv P) x)^2
    let r := fun x => |x-ξ|
    (∫ x in l..u,U x*(P x)^2+V x*(deriv P x)^2) ≤
      3*(∫ x in l..u,U x)*(P ξ)^2+
      (6*(∫ x in l..u,U x*(r x)^2)+2*(∫ x in l..u,V x))*(deriv P ξ)^2+
      (6*(∫ x in l..u,U x*(r x)^3)+2*(∫ x in l..u,V x*r x))*E := by
  intro E r
  let z₀ := 3*(P ξ)^2
  let z₁ := 6*(deriv P ξ)^2
  let z₂ := 2*(deriv P ξ)^2
  let z₃ := 6*E
  let z₄ := 2*E
  have cr : Continuous r := (continuous_id.sub continuous_const).abs
  have i₀ := ui.mul_const z₀
  have i₁ := (ui.mul_continuousOn (cr.pow 2).continuousOn).mul_const z₁
  have i₂ := vi.mul_const z₂
  have i₃ := (ui.mul_continuousOn (cr.pow 3).continuousOn).mul_const z₃
  have i₄ := (vi.mul_continuousOn cr.continuousOn).mul_const z₄
  simp only [Pi.pow_apply] at i₁ i₃
  have ip := ui.mul_continuousOn (hP.continuousOn.pow 2)
  have id := vi.mul_continuousOn (hD.continuousOn.pow 2)
  have H := intervalIntegral.integral_mono_on (hξ.1.trans hξ.2) (ip.add id)
    ((((i₀.add i₁).add i₂).add i₃).add i₄) (fun x hx => ?_)
  · change (∫ x in l..u,U x*(P x)^2+V x*(deriv P x)^2)≤∫ x in l..u,
      U x*z₀+(U x*(r x)^2)*z₁+V x*z₂+(U x*(r x)^3)*z₃+(V x*r x)*z₄ at H
    rw [intervalIntegral.integral_add (((i₀.add i₁).add i₂).add i₃) i₄,
      intervalIntegral.integral_add ((i₀.add i₁).add i₂) i₃,intervalIntegral.integral_add (i₀.add i₁) i₂,
      intervalIntegral.integral_add i₀ i₁] at H
    simp only [intervalIntegral.integral_mul_const] at H
    dsimp only [z₀,z₁,z₂,z₃,z₄] at H
    linarith only [H]
  · have R := reverse_joint_core_distance_traces P hξ hP hD hQ x hx
    change (deriv P x)^2≤2*(deriv P ξ)^2+2*r x*E ∧
      (P x)^2≤3*(P ξ)^2+6*(r x)^2*(deriv P ξ)^2+6*(r x)^3*E at R
    change U x*(P x)^2+V x*(deriv P x)^2≤U x*z₀+(U x*(r x)^2)*z₁+V x*z₂+(U x*(r x)^3)*z₃+(V x*r x)*z₄
    dsimp only [z₀,z₁,z₂,z₃,z₄]
    linarith only [mul_le_mul_of_nonneg_left R.1 (pos x hx).2,mul_le_mul_of_nonneg_left R.2 (pos x hx).1]
end KS.Stability
