import KS.Stability.Reverse.JointLocalGridRayBounds
import KS.Stability.Reverse.JointLocalMarkerSpeedCap
open Set Filter MeasureTheory
namespace KS.Stability

/-- All two-sided ray bounds use the same fixed grid and local comparison
belt. The earliest foot is allowed anywhere in the finite birth interval.
The sharp local speed bound protects the segment at every elapsed time. -/
theorem reverse_joint_local_protected_grid_rays
    (H : ℝ→ℝ→ℝ) (K : ℝ→ℝ) (Z : ℤ→ℝ→ℝ)
    {a b h T r o s L R lo hi : ℝ} (ab : a≤b) (hp : 0<h) (tp : 0≤T) (rp : 0<r)
    (M : ℝ) (mp : 0≤M)
    (hc : ∀ t∈Icc 0 T,ContinuousOn (H t) (Icc a b))
    (kc : ContinuousOn K (Icc a b)) (kl : ∀ x∈Icc a b,∀ y∈Icc a b,|K x-K y|≤M*|x-y|)
    (belt : Icc (L-M*T) (R+M*T)⊆Icc a b)
    (inner : lo-M*T≥L ∧ hi+M*T≤R)
    (close : ∀ t∈Icc 0 T,0<t → ∀ x∈Icc (L-M*T) (R+M*T),
      |finiteProtectedHLValue (H t) a b h x-finiteProtectedHLValue K a b (h+t) x|≤h*r^2*t)
    (mark : ∀ j : ℤ,o+j*s∈Icc L R → Z j 0=o+j*s ∧ AbsolutelyContinuousOnInterval (Z j) 0 T ∧
      (∀ t∈Icc 0 T, |Z j t-Z j 0|≤M*t) ∧
      ∀ᵐ t : ℝ, t∈Icc 0 T → ∃ l∈Icc a b,∃ u∈Icc a b,∃ θ∈Icc (0:ℝ) 1,
      (∀ z∈Icc a b,shallowForesightAction (H t) h (Z j t) l≤shallowForesightAction (H t) h (Z j t) z) ∧
      (∀ z∈Icc a b,shallowForesightAction (H t) h (Z j t) u≤shallowForesightAction (H t) h (Z j t) z) ∧
      deriv (Z j) t=θ*((Z j t-l)/h)+(1-θ)*((Z j t-u)/h)) :
    ∀ X∈Icc lo hi,∀ q∈Icc a b,
      (∀ z∈Icc a b,shallowForesightAction K (h+T) X q≤shallowForesightAction K (h+T) X z) →
      let v := (X-q)/(h+T)
      let A := X-T*v
      let B := (h+8*T)*(r*Real.sqrt T)
      A∈Icc L R ∧ ∀ j : ℤ,o+j*s∈Icc L R →
        (A<o+j*s → X-B≤Z j T) ∧ (o+j*s<A → Z j T≤X+B) := by
  intro X hx q hq best v A B
  have nM := mul_nonneg mp tp
  have xb : X∈Icc a b := belt ⟨by linarith [hx.1,inner.1],by linarith [hx.2,inner.2]⟩
  have hT := add_pos_of_pos_of_nonneg hp tp
  have speed : |v|≤M := reverse_joint_local_marker_speed_cap K hT mp xb hq kl best
  have cap (u : ℝ) (hu : u∈Icc 0 T) : |u*v|≤M*T := by
    rw [abs_mul,abs_of_nonneg hu.1,mul_comm M]
    exact mul_le_mul hu.2 speed (abs_nonneg _) tp
  have at0 := abs_le.mp (cap T ⟨tp,le_rfl⟩)
  have mv : (h+T)*v=X-q := by dsimp only [v]; field_simp
  have initial : A∈Icc L R := by dsimp only [A]; constructor <;> linarith [hx.1,hx.2,inner.1,inner.2,at0.1,at0.2]
  refine ⟨initial,?_⟩
  intro j hj
  obtain ⟨base,ac,disp,vel⟩ := mark j hj
  have stays (t : ℝ) (ht : t∈Icc 0 T) : Z j t∈Icc (L-M*T) (R+M*T) := by
    have H := abs_le.mp ((disp t ht).trans (mul_le_mul_of_nonneg_left ht.2 mp))
    rw [base] at H
    constructor <;> linarith [hj.1,hj.2,H.1,H.2]
  have ray (t : ℝ) (ht : t∈Icc 0 T) : q+(h+t)*v∈Icc (L-M*T) (R+M*T) := by
    have H := abs_le.mp (cap (T-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩)
    constructor <;> nlinarith only [mv,H.1,H.2,hx.1,hx.2,inner.1,inner.2,nM]
  have bound := reverse_joint_local_grid_ray_bounds H K (Z j) ab hp tp rp hc kc hq best ac vel
    (fun t ht tpos z hz => close t ht tpos z ((uIcc_subset_Icc (stays t ht) (ray t ht)) hz))
  rw [base] at bound
  exact ⟨fun h => bound.1 h.le,fun h => bound.2 h.le⟩

end KS.Stability
