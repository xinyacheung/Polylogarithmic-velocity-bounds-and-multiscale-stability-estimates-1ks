import KS.Stability.Reverse.JointLocalGridCapture
import KS.Stability.Reverse.JointLocalFreeFeetTransfer
open Set
namespace KS.Stability

/-- On one isolated wing the uniform fixed grid bounds the downward jump
of two genuine selected slopes. All incoming rays and observation
intervals are attached to the same finite birth slice and receiver box. -/
theorem reverse_joint_local_isolated_drop (H K : ℝ → ℝ)
    {l u a b h t δ E x y v w o s L R B : ℝ} (ab : a≤b) (hp : 0<h)
    (tp : 0<t) (dp : 0<δ) (sp : 0<s) (xy : x≤y)
    (hc : ContinuousOn H (Icc l u)) (kc : ContinuousOn K (Icc a b))
    (hv : v∈Icc l u) (hw : w∈Icc l u)
    (vl : ∀ z∈Icc l u,shallowForesightAction H h x v≤shallowForesightAction H h x z)
    (wr : ∀ z∈Icc l u,shallowForesightAction H h y w≤shallowForesightAction H h y z)
    (marker : ℤ → ℝ) :
    let T := h+t
    let F := finiteProtectedHLValue H l u h
    let G := finiteProtectedHLValue K a b T
    let e := 2*E/δ+δ/(2*h)+δ/(2*T)
    (∀ z∈Icc (x-δ) (y+δ), |F z-G z|≤E) →
    (∀ X∈({x-δ,y+δ} : Set ℝ),∀ q∈Icc a b,
      (∀ z∈Icc a b,shallowForesightAction K T X q≤shallowForesightAction K T X z) →
      let A := X-t*((X-q)/T)
      A∈Icc L R ∧ ∀ j : ℤ, o+j*s∈Icc L R →
        (A<o+j*s → X-B≤marker j) ∧ (o+j*s<A → marker j≤X+B)) →
    (∀ j : ℤ, o+j*s∈Icc L R → marker j∉Icc (x-δ-B) (y+δ+B)) →
    (x-v)/h-(y-w)/h ≤ s/t+2*e := by
  intro T F G e close rays iso
  by_contra! over
  have gp : s<y-x+2*δ+t*((x-v)/h-(y-w)/h-2*e) := by
    have H := mul_lt_mul_of_pos_right over tp
    have eq : (s/t)*t=s := div_mul_cancel₀ _ tp.ne'
    nlinarith only [H,eq,xy,dp]
  obtain ⟨α,hα,β,hβ,ma,mb,va,vb,_⟩ :=
    reverse_joint_local_free_feet_transfer H K ab hp (add_pos hp tp) dp xy hc kc hv hw vl wr close
  have A := rays (x-δ) (by simp) α hα ma
  have D := rays (y+δ) (by simp) β hβ mb
  obtain ⟨j,hj,hL,hR⟩ := reverse_joint_local_grid_capture (o:=o) sp tp A.1.1 D.1.2 va vb gp
  exact iso j hj ⟨(A.2 j hj).1 hL,(D.2 j hj).2 hR⟩

end KS.Stability

