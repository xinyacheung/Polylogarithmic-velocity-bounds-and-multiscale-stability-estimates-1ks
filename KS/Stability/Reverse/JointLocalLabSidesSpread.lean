import KS.Stability.Reverse.JointLocalPhysicalIsolatedSides
open Set
namespace KS.Stability

/-- Move normalized receiving strips into lab coordinates and give both
flanks a single upper bound for the full receiver width. -/
theorem reverse_joint_local_lab_sides_spread (G : ℝ→ℝ)
    {z c D shift h M T step ρ a b : ℝ} (cp : 0≤c) (ht : 0≤h+T)
    (sides : ∀ q∈({(z+c,z+D),(z-D,z-c)} : Set (ℝ×ℝ)),
      ∀ x∈Icc (q.1-h*M+shift) (q.2+h*M+shift),∀ y∈Icc (q.1-h*M+shift) (q.2+h*M+shift),
      ∀ v∈Icc a b,∀ w∈Icc a b,
      (∀ f∈Icc a b,shallowForesightAction G h x v≤shallowForesightAction G h x f) →
      (∀ f∈Icc a b,shallowForesightAction G h y w≤shallowForesightAction G h y f) →
      |(x-v)/h-(y-w)/h|≤max (step/T) ((q.2+h*M-(q.1-h*M))/(h+T))+6*ρ) :
    let Z := z+shift
    let K := max (step/T) ((D+2*h*M)/(h+T))+6*ρ
    ∀ q∈({(Z+c,Z+D),(Z-D,Z-c)} : Set (ℝ×ℝ)),
      ∀ x∈Icc (q.1-h*M) (q.2+h*M),∀ y∈Icc (q.1-h*M) (q.2+h*M),
      ∀ v∈Icc a b,∀ w∈Icc a b,
      (∀ f∈Icc a b,shallowForesightAction G h x v≤shallowForesightAction G h x f) →
      (∀ f∈Icc a b,shallowForesightAction G h y w≤shallowForesightAction G h y f) →
      |(x-v)/h-(y-w)/h|≤K := by
  intro Z K q hq
  let t := (q.1-shift,q.2-shift)
  have both : t∈({(z+c,z+D),(z-D,z-c)} : Set (ℝ×ℝ)) ∧ t.2-t.1=D-c := by
    rcases Set.mem_insert_iff.mp hq with rfl|e
    · have eq : t=(z+c,z+D) := by dsimp only [t,Z]; congr 1 <;> ring
      rw [eq]; exact ⟨by simp,by dsimp; ring⟩
    · rcases Set.mem_singleton_iff.mp e with rfl
      have eq : t=(z-D,z-c) := by dsimp only [t,Z]; congr 1 <;> ring
      rw [eq]; exact ⟨by simp,by dsimp; ring⟩
  have B := sides t both.1
  rw [show t.1-h*M+shift=q.1-h*M by dsimp only [t]; ring,
    show t.2+h*M+shift=q.2+h*M by dsimp only [t]; ring] at B
  intro x hx y hy v hv w hw vm wm
  apply (B x hx y hy v hv w hw vm wm).trans
  apply add_le_add_left
  apply max_le_max_left
  apply div_le_div_of_nonneg_right _ ht
  linarith only [both.2,cp]

end KS.Stability
