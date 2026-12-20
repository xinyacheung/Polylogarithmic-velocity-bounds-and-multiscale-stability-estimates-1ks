import KS.Stability.JointWalls.LocalActiveWidth
import KS.Stability.JointWalls.MarkedMovementCells
import KS.Stability.FiniteIntervals.AffineWallCover
import KS.Stability.PhysicalSpace.WindowMass
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Build all active clipped children of a mother in one family and solve
on one actual time partition. A positive-width child follows from its
active source and receiver, even when a boundary grid midpoint lies outside
the mother. No extra clamped evolution or chosen derivative cap is assumed. -/
theorem joint_wall_active_marked_mesh {m z : ℕ} (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (L D : ℝ → ℝ) (a b base vm ℓ W : ℝ) (u : Fin m → ℝ) (src dst : Fin m → ℤ)
    (coarse : Fin (z+1) → ℝ) (ord : Monotone coarse) (st : coarse 0=a) (en : coarse (Fin.last z)=b) (ρ : ℝ) (rp : 0<ρ) (ha : 0<a) (hab : a≤b) (hp : 0<ℓ) (wp : 0<W) (size : 4*ℓ≤W)
    (C : WallCover L (fun t=>L t+D t) a b)
    (conv : Convex ℝ (jointWallInteriorOn a b L (fun t=>L t+D t)))
    (wide : ∀ t∈Icc a b,0<D t)
    (move : ∀ i,|u i-vm| *(b-a)≤W/4)
    (near : ∀ i,(dst i-src i).natAbs≤1)
    (left : ∀ i,src i∈motherGridIndices (L a) (D a) (base+vm*a) ℓ)
    (right : ∀ i,dst i∈motherGridIndices (L b) (D b) (base+vm*b) ℓ) :
    let o := fun i=>base+(dst i:ℝ)*ℓ+ℓ/2+(vm-u i)*b
    let L' : Fin (m+1) → ℝ → ℝ := Fin.cases L (fun i t=>max (L t) (o i-3*W+u i*t))
    let R' : Fin (m+1) → ℝ → ℝ := Fin.cases (fun t=>L t+D t) (fun i t=>min (L t+D t) (o i+3*W+u i*t))
    (∀ i t,t∈Icc a b → L' i t<R' i t) ∧
    (∀ i,Convex ℝ (jointWallInteriorOn a b (L' i) (R' i))) ∧
    ∃ (M : ℝ) (n : ℕ) (time : Fin (n+1) → ℝ) (T : Fin n → ℝ≥0) (cut : Fin (z+1) → Fin (n+1))
      (U : (i : Fin (m+1)) → (j : Fin n) → CanonicalWallCell φ hφ (time j.castSucc) (T j) M),
      time 0=a ∧ time (Fin.last n)=b ∧ Monotone time ∧ cut 0=0 ∧ Monotone cut ∧ (∀ i,time (cut i)=coarse i) ∧ (∀ j,time j.castSucc+(T j).val=time j.succ) ∧
      ∀ i j,|(U i j).v| * (T j).val≤ρ ∧ |(U i j).v+(U i j).e| * (T j).val≤ρ ∧ ∀ r,r∈Icc 0 (T j).val → L' i (time j.castSucc+r)=(U i j).l+(U i j).v*r ∧
        R' i (time j.castSucc+r)-L' i (time j.castSucc+r)=(U i j).d+(U i j).e*r := by
  intro o L' R'
  have chart (i : Fin m) (t : ℝ) : L' i.succ t=max (L t) (o i+u i*t-3*W) ∧
      R' i.succ t=min (L t+D t) (o i+u i*t+3*W) := by
    change max _ (o i-3*W+u i*t)=_ ∧ min _ (o i+3*W+u i*t)=_
    exact ⟨congrArg (max (L t)) (by ring),congrArg (min (L t+D t)) (by ring)⟩
  have pos (i : Fin (m+1)) : ∀ t∈Icc a b,L' i t<R' i t := by
    induction i using Fin.cases with
    | zero => exact fun t ht=>lt_add_of_pos_right _ (wide _ ht)
    | succ i =>
      intro t ht
      rw [(chart i t).1,(chart i t).2]
      exact joint_wall_local_active_width L D a b base vm ℓ (u i) W (dst i) (src i)
        hab (wide _ ⟨le_rfl,hab⟩) (wide _ ⟨hab,le_rfl⟩) hp wp conv size (move i) (near i) (right i) (left i) t ht
  have hull (i : Fin (m+1)) : Convex ℝ (jointWallInteriorOn a b (L' i) (R' i)) := by
    induction i using Fin.cases with
    | zero => exact conv
    | succ i => exact joint_wall_local_clip_interior _ _ _ _ conv (o i) (u i) W (fun t _=>chart i t)
  have covers (i : Fin (m+1)) : WallCover (L' i) (R' i) a b := by
    induction i using Fin.cases with
    | zero => exact C
    | succ i => exact insert_right_wall (insert_left_wall C (o i-3*W) (u i)) (o i+3*W) (u i)
  obtain ⟨M,lip⟩ := physicalKSHeightSlope_uniform_lipschitz φ hφ ha hab
  refine ⟨pos,hull,M,?_⟩
  exact joint_wall_marked_movement_cells L' R' (fun _=>M) coarse ord st en rp ha hab covers pos (fun _ t ht x _=>by
    apply (le_abs_self _).trans
    simpa only [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz (x₀:=x) (lip t ht))
end KS.Stability