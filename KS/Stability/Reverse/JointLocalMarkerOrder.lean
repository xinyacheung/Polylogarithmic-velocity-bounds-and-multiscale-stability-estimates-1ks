import KS.Stability.DeepWings.ActualForesightOneSided
open Set
namespace KS.Stability

/-- All convex combinations of the two actual finite-foot velocities
obey the same one-sided Lipschitz bound, including discontinuity points. -/
theorem reverse_joint_local_marker_order (H : ℝ→ℝ) {a b h x y p q : ℝ}
    (hp : 0<h) (xy : x<y) (hc : ContinuousOn H (Icc a b))
    (V : ∀ X∈({(x,p),(y,q)} : Set (ℝ×ℝ)), ∃ l∈Icc a b,∃ u∈Icc a b,∃ θ∈Icc (0:ℝ) 1,
      (∀ z∈Icc a b,shallowForesightAction H h X.1 l≤shallowForesightAction H h X.1 z) ∧
      (∀ z∈Icc a b,shallowForesightAction H h X.1 u≤shallowForesightAction H h X.1 z) ∧
      X.2=θ*((X.1-l)/h)+(1-θ)*((X.1-u)/h)) : q-p≤(y-x)/h := by
  obtain ⟨l,hl,u,hu,s,hs,lm,um,ep⟩ := V (x,p) (by simp)
  obtain ⟨v,hv,w,hw,t,ht,vm,wm,eq⟩ := V (y,q) (by simp)
  have pick (o : ℝ) (ho : o∈Icc a b)
      (om : ∀ z∈Icc a b,shallowForesightAction H h y o≤shallowForesightAction H h y z) :
      (y-o)/h-p≤(y-x)/h := by
    have H₁ := actual_deep_wing_foresight_foot_order hp xy hc hl ho lm om
    have H₂ := actual_deep_wing_foresight_foot_order hp xy hc hu ho um om
    dsimp only at ep
    nlinarith only [ep,mul_le_mul_of_nonneg_left H₁ hs.1,mul_le_mul_of_nonneg_left H₂ (sub_nonneg.mpr hs.2)]
  dsimp only at eq
  nlinarith only [eq,mul_le_mul_of_nonneg_left (pick v hv vm) ht.1,
    mul_le_mul_of_nonneg_left (pick w hw wm) (sub_nonneg.mpr ht.2)]

end KS.Stability
