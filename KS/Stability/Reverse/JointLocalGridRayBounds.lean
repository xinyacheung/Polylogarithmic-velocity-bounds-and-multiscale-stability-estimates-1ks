import KS.Stability.Reverse.JointLocalActualMarkerTube
open Set Filter MeasureTheory
namespace KS.Stability

/-- Two-sided grid-ray bracketing at the actual terminal receiver. The
initial comparison uses the common marker base at age h; the earliest
minimizer itself is at age zero and is not the grid base. -/
theorem reverse_joint_local_grid_ray_bounds (H : ℝ → ℝ → ℝ) (K M : ℝ → ℝ)
    {a b c d h T r X q : ℝ} (cd : c≤d) (hp : 0<h) (tp : 0≤T) (rp : 0<r)
    (hc : ∀ t∈Icc 0 T, ContinuousOn (H t) (Icc a b))
    (kc : ContinuousOn K (Icc c d)) (qm : q∈Icc c d)
    (terminal : ∀ z∈Icc c d,shallowForesightAction K (h+T) X q≤shallowForesightAction K (h+T) X z)
    (ac : AbsolutelyContinuousOnInterval M 0 T)
    (vel : ∀ᵐ t : ℝ, t∈Icc 0 T → ∃ l∈Icc a b, ∃ u∈Icc a b, ∃ θ∈Icc (0:ℝ) 1,
      (∀ z∈Icc a b,shallowForesightAction (H t) h (M t) l≤shallowForesightAction (H t) h (M t) z) ∧
      (∀ z∈Icc a b,shallowForesightAction (H t) h (M t) u≤shallowForesightAction (H t) h (M t) z) ∧
      deriv M t=θ*((M t-l)/h)+(1-θ)*((M t-u)/h)) :
    let v := (X-q)/(h+T)
    let A := X-T*v
    let B := (h+8*T)*(r*Real.sqrt T)
    let Y := fun t => q+(h+t)*v
    (∀ t∈Icc 0 T, 0<t → ∀ z∈uIcc (M t) (Y t),
      |finiteProtectedHLValue (H t) a b h z-finiteProtectedHLValue K c d (h+t) z|≤h*r^2*t) →
    (A≤M 0 → X-B≤M T) ∧ (M 0≤A → M T≤X+B) := by
  intro v A B Y close
  have hT := add_pos_of_pos_of_nonneg hp tp
  have mv : (h+T)*v=X-q := by dsimp only [v]; field_simp
  have init : A=q+h*v := by dsimp only [A]; linarith only [mv]
  have term : Y T=X := by dsimp only [Y]; linarith only [mv]
  have foot : ∀ z∈Icc c d,shallowForesightAction K (h+T) (q+(h+T)*v) q≤shallowForesightAction K (h+T) (q+(h+T)*v) z := by
    change ∀ z∈Icc c d,shallowForesightAction K (h+T) (Y T) q≤shallowForesightAction K (h+T) (Y T) z
    rwa [term]
  have run (s : ℝ) (sg : s=1 ∨ s= -1) (start : s*(q+h*v-M 0)≤0) : s*(Y T-M T)≤B := by
    apply reverse_joint_local_actual_marker_tube H K M cd hp tp rp (show s^2=1 by rcases sg with rfl|rfl <;> norm_num) hc kc qm foot start ac _ vel
    intro t ht pos far z hz
    apply close t ht pos
    change z∈Icc 0 (s*(Y t-M t)) at hz
    rcases sg with rfl|rfl
    · rw [uIcc_of_le (by linarith [hz.1,hz.2] : M t≤Y t)]
      constructor <;> linarith [hz.1,hz.2]
    · rw [uIcc_of_ge (by linarith [hz.1,hz.2] : Y t≤M t)]
      constructor <;> linarith [hz.1,hz.2]
  constructor
  · intro order
    have H := run 1 (.inl rfl) (by linarith only [order,init])
    linarith only [term,H]
  · intro order
    have H := run (-1) (.inr rfl) (by linarith only [order,init])
    linarith only [term,H]

end KS.Stability
