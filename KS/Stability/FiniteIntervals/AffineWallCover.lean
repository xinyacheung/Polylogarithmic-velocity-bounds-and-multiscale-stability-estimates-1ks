import KS.Stability.Estimates.AffineWallCharts
open Set
namespace KS.Stability
theorem WallCover.congr {L R L' R' : ℝ → ℝ} {a b : ℝ} (C : WallCover L R a b)
    (hl : ∀ t,L t=L' t) (hr : ∀ t,R t=R' t) : WallCover L' R' a b := by
  induction C with
  | leaf hab p v q e hL hR =>
    exact .leaf hab p v q e (fun t ht => (hl t).symm.trans (hL t ht))
      (fun t ht => (hr t).symm.trans (hR t ht))
  | join _ _ h j => exact .join h j

theorem WallCover.reflect {L R : ℝ → ℝ} {a b : ℝ} (C : WallCover L R a b) :
    WallCover (fun t => -R t) (fun t => -L t) a b := by
  induction C with
  | leaf hab p v q e hL hR =>
    exact .leaf hab (-q) (-e) (-p) (-v) (fun t ht => by rw [hR t ht]; ring) (fun t ht => by rw [hL t ht]; ring)
  | join _ _ h j => exact .join h j

theorem insert_right_wall {L R : ℝ → ℝ} {a b : ℝ} (C : WallCover L R a b) (P V : ℝ) :
    WallCover L (fun t => min (R t) (P+V*t)) a b := by
  have H := (insert_left_wall C.reflect (-P) (-V)).reflect
  apply H.congr
  · intro t; exact neg_neg _
  · intro t
    rw [show -P+-V*t=-(P+V*t) by ring]
    rcases le_total (R t) (P+V*t) with h|h
    · rw [max_eq_left (neg_le_neg h),min_eq_left h,neg_neg]
    · rw [max_eq_right (neg_le_neg h),min_eq_right h,neg_neg]

/-- Recursive intersection with every actual tube in the supplied finite family. -/
def foldWalls (walls : List ((ℝ × ℝ) × (ℝ × ℝ))) (L R : ℝ → ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  walls.foldl (fun w z => (fun t => max (w.1 t) (z.1.1+z.1.2*t),fun t => min (w.2 t) (z.2.1+z.2.2*t))) (L,R)
theorem finite_affine_wall_cover (walls : List ((ℝ × ℝ) × (ℝ × ℝ))) (L R : ℝ → ℝ)
    {a b : ℝ} (C : WallCover L R a b) :
    WallCover (foldWalls walls L R).1 (foldWalls walls L R).2 a b := by
  induction walls generalizing L R with
  | nil => exact C
  | cons z zs IH => exact IH _ _ (insert_right_wall (insert_left_wall C z.1.1 z.1.2) z.2.1 z.2.2)

end KS.Stability
