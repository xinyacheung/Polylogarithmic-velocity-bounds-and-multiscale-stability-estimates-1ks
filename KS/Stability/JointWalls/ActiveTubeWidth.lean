import KS.Stability.JointWalls.GridLifts
import Mathlib.Analysis.Convex.Function
open Set Filter MeasureTheory
namespace KS.Stability
def jointWallInterior (L R : ℝ → ℝ) : Set (ℝ × ℝ) := {z | L z.1<z.2 ∧ z.2<R z.1}

theorem joint_wall_affine_interior (p v q e : ℝ) :
    Convex ℝ (jointWallInterior (fun t => p+v*t) (fun t => q+e*t)) := by
  apply convex_iff_forall_pos.mpr
  intro x hx y hy a b ha hb ab
  change p+v*x.1<x.2 ∧ x.2<q+e*x.1 at hx
  change p+v*y.1<y.2 ∧ y.2<q+e*y.1 at hy
  change p+v*(a*x.1+b*y.1)<a*x.2+b*y.2 ∧ a*x.2+b*y.2<q+e*(a*x.1+b*y.1)
  exact ⟨by nlinarith only [mul_lt_mul_of_pos_left hx.1 ha,mul_lt_mul_of_pos_left hy.1 hb,congrArg (fun z : ℝ => z*p) ab],
    by nlinarith only [mul_lt_mul_of_pos_left hx.2 ha,mul_lt_mul_of_pos_left hy.2 hb,congrArg (fun z : ℝ => z*q) ab]⟩

theorem joint_wall_clip_interior {L R : ℝ → ℝ} (C : Convex ℝ (jointWallInterior L R)) (o u W : ℝ) :
    Convex ℝ (jointWallInterior (fun t => max (L t) (o+u*t-3*W)) (fun t => min (R t) (o+u*t+3*W))) := by
  have E : jointWallInterior (fun t => max (L t) (o+u*t-3*W)) (fun t => min (R t) (o+u*t+3*W))=
      jointWallInterior L R ∩ jointWallInterior (fun t => o-3*W+u*t) (fun t => o+3*W+u*t) := by
    ext z
    change max _ _<_ ∧ _<min _ _ ↔ (_ ∧ _) ∧ (_ ∧ _)
    rw [max_lt_iff,lt_min_iff,show o+u*z.1-3*W=o-3*W+u*z.1 by ring,show o+u*z.1+3*W=o+3*W+u*z.1 by ring]
    tauto
  rw [E]
  exact C.inter (joint_wall_affine_interior ..)

theorem joint_wall_width_of_endpoints {L R : ℝ → ℝ} {a b x y : ℝ}
    (C : Convex ℝ (jointWallInterior L R)) (ab : a≤b) (hx : x∈Ioo (L a) (R a)) (hy : y∈Ioo (L b) (R b)) :
    ∀ t∈Icc a b,L t<R t := by
  intro t ht
  have st : t∈segment ℝ a b := by rw [segment_eq_Icc ab];exact ht
  obtain ⟨c,d,hc,hd,one,atT⟩ := st
  have comb := C (x:=(a,x)) (y:=(b,y)) hx hy hc hd one
  change L (c*a+d*b)<c*x+d*y ∧ c*x+d*y<R (c*a+d*b) at comb
  change c*a+d*b=t at atT
  rw [atT] at comb
  exact comb.1.trans comb.2

private theorem grid_point (l d o ℓ : ℝ) (i : ℤ) (hd : 0<d) (hℓ : 0<ℓ)
    (active : i∈motherGridIndices l d o ℓ) :
    ∃ x,x∈Ioo l (l+d) ∧ x∈Icc (o+(i:ℝ)*ℓ) (o+((i:ℝ)+1)*ℓ) := by
  obtain ⟨left,right⟩ := (Finset.mem_filter.mp active).2
  have room : max l (o+(i:ℝ)*ℓ)<min (l+d) (o+((i:ℝ)+1)*ℓ) :=
    max_lt (lt_min (lt_add_of_pos_right _ hd) right) (lt_min left (by linarith only [hℓ]))
  obtain ⟨x,lo,hi⟩ := exists_between room
  exact ⟨x,⟨(le_max_left ..).trans_lt lo,hi.trans_le (min_le_left ..)⟩,
    ⟨(le_max_right ..).trans lo.le,hi.le.trans (min_le_right ..)⟩⟩

/-- Only active cells enter the mother Schur sum. A source/receiver near
pair has interior child points at both ends, hence it has positive
physical width at every time regardless of other collapsing components. -/
theorem joint_wall_active_tube_width (L D : ℝ → ℝ) (a b base vm ℓ u W : ℝ) (i j : ℤ)
    (ab : a≤b) (wa : 0<D a) (wb : 0<D b) (hℓ : 0<ℓ) (hw : 0<W)
    (C : Convex ℝ (jointWallInterior L (fun t => L t+D t)))
    (cell : 4*ℓ≤W) (move : |u-vm| *(b-a)≤W/4) (near : (i-j).natAbs≤1)
    (recv : i∈motherGridIndices (L b) (D b) (base+vm*b) ℓ)
    (src : j∈motherGridIndices (L a) (D a) (base+vm*a) ℓ) :
    let o := base+(i:ℝ)*ℓ+ℓ/2+(vm-u)*b
    ∀ t∈Icc a b,max (L t) (o+u*t-3*W)<min (L t+D t) (o+u*t+3*W) := by
  intro o
  have move' : |(u-vm)*(b-a)|≤W/4 := by simpa only [abs_mul,abs_of_nonneg (sub_nonneg.mpr ab)] using move
  have G := near_grid_child_geometry (base+vm*a) 0 u vm 1 W ℓ (b-a) i j zero_lt_one hw hℓ
    (by simpa only [one_mul] using cell) (by simpa only [one_mul] using move') near
  dsimp only at G
  simp only [zero_add,one_mul,div_one] at G
  have oa : base+vm*a+(i:ℝ)*ℓ+ℓ/2+vm*(b-a)-u*(b-a)=o+u*a := by dsimp [o];ring
  rw [oa] at G
  obtain ⟨x,hx,hgx⟩ := grid_point (L a) (D a) (base+vm*a) ℓ j wa hℓ src
  obtain ⟨y,hy,hgy⟩ := grid_point (L b) (D b) (base+vm*b) ℓ i wb hℓ recv
  have ex := abs_le.mp (G.1 x hgx)
  have ey := abs_le.mp (G.2 (y-u*(b-a)) (by
    exact ⟨by linarith only [hgy.1],by linarith only [hgy.2]⟩))
  apply joint_wall_width_of_endpoints (x:=x) (y:=y) (joint_wall_clip_interior C o u W) ab
  · exact ⟨max_lt hx.1 (by linarith only [ex.1,hw]),lt_min hx.2 (by linarith only [ex.2,hw])⟩
  · exact ⟨max_lt hy.1 (by linarith only [ey.1,hw]),lt_min hy.2 (by linarith only [ey.2,hw])⟩
end KS.Stability