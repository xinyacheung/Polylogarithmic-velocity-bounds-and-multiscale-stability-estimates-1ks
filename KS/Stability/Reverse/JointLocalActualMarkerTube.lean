import KS.Stability.Reverse.JointLocalMarkerCrossing
import KS.Stability.Reverse.JointLocalRayTube
import KS.Stability.Reverse.JointLocalFreeRayFoot
open Set Filter MeasureTheory
namespace KS.Stability

/-- A fixed grid marker on the actual finite short-value field is
trapped to one side of a genuine free incoming ray. The height comparison
is restricted to the protected segment joining these two observers. -/
theorem reverse_joint_local_actual_marker_tube
    (H : ℝ → ℝ → ℝ) (K M : ℝ → ℝ) {a b c d h T r s q v : ℝ}
    (cd : c≤d) (hp : 0<h) (tp : 0≤T) (rp : 0<r) (ss : s^2=1)
    (hc : ∀ t∈Icc 0 T, ContinuousOn (H t) (Icc a b))
    (kc : ContinuousOn K (Icc c d)) (qm : q∈Icc c d)
    (terminal : ∀ z∈Icc c d,
      shallowForesightAction K (h+T) (q+(h+T)*v) q≤shallowForesightAction K (h+T) (q+(h+T)*v) z)
    (init : s*(q+h*v-M 0)≤0) (ac : AbsolutelyContinuousOnInterval M 0 T) :
    let Y := fun t => q+(h+t)*v
    let D := fun t => s*(Y t-M t)
    (∀ t∈Icc 0 T, 0<t → h*(r*Real.sqrt t)≤D t →
      ∀ z∈Icc 0 (D t), |finiteProtectedHLValue (H t) a b h (M t+s*z)-
        finiteProtectedHLValue K c d (h+t) (M t+s*z)|≤h*r^2*t) →
    (∀ᵐ t : ℝ, t∈Icc 0 T → ∃ l∈Icc a b, ∃ u∈Icc a b, ∃ θ∈Icc (0:ℝ) 1,
      (∀ z∈Icc a b,shallowForesightAction (H t) h (M t) l≤shallowForesightAction (H t) h (M t) z) ∧
      (∀ z∈Icc a b,shallowForesightAction (H t) h (M t) u≤shallowForesightAction (H t) h (M t) z) ∧
      deriv M t=θ*((M t-l)/h)+(1-θ)*((M t-u)/h)) →
    s*(Y T-M T)≤(h+8*T)*(r*Real.sqrt T) := by
  intro Y D close velocity
  have yc : ContDiff ℝ 1 Y := by dsimp only [Y]; fun_prop
  have dc : AbsolutelyContinuousOnInterval D 0 T := by
    exact AbsolutelyContinuousOnInterval.const_mul s (yc.contDiffOn.absolutelyContinuousOnInterval.sub ac)
  apply reverse_joint_local_ray_tube D hp rp.le tp (by simpa [D,Y] using init) dc
  filter_upwards [velocity,ac.ae_differentiableAt] with t vel md
  intro ht tpos far
  have htp := add_pos hp tpos
  have sq := Real.sq_sqrt tpos.le
  let δ := h*(r*Real.sqrt t)
  have dp : 0<δ := mul_pos hp (mul_pos rp (Real.sqrt_pos.mpr tpos))
  obtain ⟨l,hl,u,hu,θ,hθ,lm,um,ds⟩ := vel ht
  have ray := (reverse_joint_local_free_ray_foot K htp (add_le_add_right ht.2 h)
    qm terminal).1
  have same : M t+s*D t=Y t := by dsimp only [D]; linear_combination (Y t-M t)*ss
  have trueMin : ∀ z∈Icc c d,shallowForesightAction K (h+t) (M t+s*D t) q≤
      shallowForesightAction K (h+t) (M t+s*D t) z := by rw [same]; exact ray
  have hit := reverse_joint_local_marker_crossing (H t) K cd hp htp ss dp far hθ
    (hc t ht) kc hl hu qm lm um trueMin (close t ht tpos far)

  rw [same,←ds] at hit
  have yv : (Y t-q)/(h+t)=v := by dsimp only [Y]; field_simp; ring
  rw [yv] at hit
  have yd : HasDerivAt Y v t := by
    convert (((hasDerivAt_id t).const_add h).mul_const v).const_add q using 1 <;> simp [Y]
  have DD := ((yd.sub (md (by rwa [uIcc_of_le tp])).hasDerivAt).const_mul s).deriv
  change deriv (fun z => s*(Y z-M z)) t≤_
  change deriv (fun z => s*(Y z-M z)) t = s*(v-deriv M t) at DD
  rw [DD]
  have width : 2*(h*r^2*t)/δ+δ/(2*h)=(5/2:ℝ)*(r*Real.sqrt t) := by
    dsimp only [δ]
    field_simp
    nlinarith only [sq]
  linarith only [hit,width]

end KS.Stability


