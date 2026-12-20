import KS.Stability.JointWalls.PhysicalReceiverWindow
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Clip at a genuine near pair in the frame of the protected receiver.
The same physical history qualifies the new window at every point.
Its width is at most six cutoff widths, including at the boundary. -/
theorem signed_macro_clipped_window {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {A : ℕ → ℝ} {n : ℕ} {d α : ℝ} (w : JointWallPhysicalReceiverWindow φ hφ A n d α)
    (base vm ℓ W : ℝ) (i z : ℤ) (ell : 0<ℓ) (size : 4*ℓ≤W) (near : (i-z).natAbs≤1)
    (dst : i∈motherGridIndices (w.L w.b) (w.D w.b) (base+vm*w.b) ℓ)
    (src : z∈motherGridIndices (w.L w.a) (w.D w.a) (base+vm*w.a) ℓ) :
    let o := base+(i:ℝ)*ℓ+ℓ/2
    ∃ c : JointWallPhysicalReceiverWindow φ hφ A n d α,
      c.history=w.history ∧ c.a=w.a ∧ c.b=w.b ∧
      (∀ s,c.L s=max (w.L s) (o-3*W+vm*s) ∧ c.L s+c.D s=min (w.L s+w.D s) (o+3*W+vm*s)) ∧
      ∀ s x,x∈Icc (c.L s) (c.L s+c.D s) → x∈Icc (w.L s) (w.L s+w.D s) ∧ |x-(o+vm*s)|≤3*W := by
  intro o
  let L := fun s => max (w.L s) (o-3*W+vm*s)
  let R := fun s => min (w.L s+w.D s) (o+3*W+vm*s)
  have wp : 0<W := by linarith
  have move : |vm-vm| *(w.b-w.a)≤W/4 := by simp; linarith
  have raw := joint_wall_local_active_width w.L w.D w.a w.b base vm ℓ vm W i z w.ordered
    (w.wide _ ⟨le_rfl,w.ordered⟩) (w.wide _ ⟨w.ordered,le_rfl⟩) ell wp w.hull size move near dst src
  have shape (s) : L s=max (w.L s) (o+vm*s-3*W) ∧ R s=min (w.L s+w.D s) (o+vm*s+3*W) := by
    constructor <;> dsimp only [L,R] <;> congr 1 <;> ring
  have wide (s) (hs : s∈Icc w.a w.b) : L s<R s := by
    rw [(shape s).1,(shape s).2]
    simpa only [sub_self,zero_mul,add_zero,o] using raw s hs
  have endw (s) : L s+(R s-L s)=R s := by ring
  have covers := insert_right_wall (insert_left_wall w.cover (o-3*W) vm) (o+3*W) vm
  have hull := joint_wall_local_clip_interior w.L (fun s=>w.L s+w.D s) L R w.hull o vm W (fun s _=>shape s)
  have within (s x) (hx : x∈Icc (L s) (R s)) : x∈Icc (w.L s) (w.L s+w.D s) ∧ |x-(o+vm*s)|≤3*W := by
    have low := le_max_right (w.L s) (o-3*W+vm*s)
    have hi := min_le_right (w.L s+w.D s) (o+3*W+vm*s)
    refine ⟨⟨(le_max_left ..).trans hx.1,hx.2.trans (min_le_left ..)⟩,abs_le.mpr ⟨?_,?_⟩⟩
    · linarith only [low.trans hx.1]
    · linarith only [hx.2.trans hi]
  let c : JointWallPhysicalReceiverWindow φ hφ A n d α :=
    { history:=w.history, a:=w.a, b:=w.b, L:=L, D:=fun s=>R s-L s, start:=w.start, ordered:=w.ordered,
      cover:=by simp_rw [endw]; exact covers,
      hull:=by simp_rw [endw]; exact hull,
      wide:=fun s hs=>sub_pos.mpr (wide s hs), time:=w.time,
      space:=fun k s hs x hx=>w.space k s hs x (within s x (by simpa only [endw] using hx)).1 }
  refine ⟨c,rfl,rfl,rfl,fun s=>⟨rfl,endw s⟩,?_⟩
  intro s x hx
  exact within s x (by simpa only [c,endw] using hx)
end KS.Stability


