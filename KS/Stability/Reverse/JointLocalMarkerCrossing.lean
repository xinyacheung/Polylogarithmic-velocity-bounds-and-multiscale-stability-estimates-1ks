import KS.Stability.Reverse.JointLocalCrossSupport
import KS.Stability.Reverse.JointOrientedFreeValue
open Set
namespace KS.Stability

/-- At one elapsed time, compare the actual two-foot marker speed with the
incoming free ray on either side. Both height-error tests are on the
closed segment between them, within the prescribed local receiver band. -/
theorem reverse_joint_local_marker_crossing (H K : ℝ → ℝ)
    {a b c d h T x s D δ E v w q θ : ℝ} (cd : c≤d) (hp : 0<h)
    (tp : 0<T) (ss : s^2=1) (dp : 0<δ) (δD : δ≤D) (θm : θ∈Icc 0 1)
    (HC : ContinuousOn H (Icc a b)) (KC : ContinuousOn K (Icc c d))
    (vm : v∈Icc a b) (wm : w∈Icc a b) (qm : q∈Icc c d)
    (vmin : ∀ z∈Icc a b,shallowForesightAction H h x v≤shallowForesightAction H h x z)
    (wmin : ∀ z∈Icc a b,shallowForesightAction H h x w≤shallowForesightAction H h x z)
    (qmin : ∀ z∈Icc c d,shallowForesightAction K T (x+s*D) q≤shallowForesightAction K T (x+s*D) z) :
    let F := finiteProtectedHLValue H a b h
    let G := finiteProtectedHLValue K c d T
    let p := θ*((x-v)/h)+(1-θ)*((x-w)/h)
    let u := (x+s*D-q)/T
    (∀ z∈Icc 0 D,|F (x+s*z)-G (x+s*z)|≤E) →
      s*(u-p)≤D/T+2*E/δ+δ/(2*h) := by
  intro F G p u close
  have cf := reverse_joint_oriented_free_value K cd tp ss KC (x := x) (d := D)
  have f1 := actual_deep_wing_finite_foresight_support hp HC vm vmin (x+s*δ)
  have f2 := actual_deep_wing_finite_foresight_support hp HC wm wmin (x+s*δ)
  have g := actual_deep_wing_finite_foresight_support tp KC qm qmin x
  have fd : x+s*δ-x=s*δ := by ring
  have gd : x-(x+s*D)= -(s*D) := by ring
  rw [fd,mul_pow,ss,one_mul] at f1 f2
  rw [gd,neg_sq,mul_pow,ss,one_mul] at g
  have act : F (x+s*δ)≤ F x+s*p*δ+δ^2/(2*h) := by
    dsimp only [p,F]
    nlinarith only [mul_le_mul_of_nonneg_left f1 θm.1,
      mul_le_mul_of_nonneg_left f2 (sub_nonneg.mpr θm.2)]
  have fr : G x≤G (x+s*D)-(s*u)*D+D^2/(2*T) := by
    dsimp only [G,u]
    linarith only [g]
  have zero : x+s*0=x := by ring
  have point₀ := close 0 ⟨le_rfl,dp.le.trans δD⟩
  have pointδ := close δ ⟨dp.le,δD⟩
  rw [zero] at point₀
  have hit := reverse_joint_local_cross_support (fun z => F (x+s*z))
    (fun z => G (x+s*z)) hp tp dp δD cf
    (by simpa only [zero] using point₀) pointδ (p := s*p) (v := s*u)
    (by simpa only [zero] using act) (by simpa only [zero] using fr)
  linarith only [hit]

end KS.Stability
