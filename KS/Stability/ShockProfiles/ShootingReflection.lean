import KS.Stability.ShockProfiles.SeriesRealSpatialODE
open Set Filter
open scoped Topology
namespace KS.Stability
noncomputable def shockExtend (s : ℝ) (f : ℝ→ℝ) (x : ℝ) : ℝ :=
  if x<0 then s*f (-x) else f x
/-- The extension has its genuine derivative even at the join, under
the two one-point matching equalities for this jet and the next. -/
theorem shock_extend_deriv (s : ℝ) (f g : ℝ→ℝ) (der : ∀ t,0≤t → HasDerivAt f (g t) t)
    (match₀ : s*f 0=f 0) (match₁ : -s*g 0=g 0) (x : ℝ) :
    HasDerivAt (shockExtend s f) (shockExtend (-s) g x) x := by
  have negD (t : ℝ) (ht : t≤0) : HasDerivAt (fun y=>s*f (-y)) (-s*g (-t)) t := by
    have H := ((der (-t) (neg_nonneg.mpr ht)).comp t (hasDerivAt_id t).neg).const_mul s
    convert H using 1 <;> first | rfl | ring
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · rw [shockExtend,ite_eq_left hx]
    apply (negD x hx.le).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [shockExtend,hy]
  · have R : HasDerivWithinAt (shockExtend s f) (g 0) (Ici 0) 0 :=
      (der 0 le_rfl).hasDerivWithinAt.congr (fun t ht=>by simp [shockExtend,not_lt.mpr (show 0≤t from ht)]) (by simp [shockExtend])
    have L := (negD 0 le_rfl).hasDerivWithinAt (s:=Iio (0:ℝ))
    simp only [neg_zero,match₁] at L
    have L' : HasDerivWithinAt (shockExtend s f) (g 0) (Iio 0) 0 :=
      L.congr (fun t ht=>by simp [shockExtend,show t<0 from ht]) (by simp [shockExtend,match₀])
    simpa [shockExtend,Iio_union_Ici] using L'.union R
  · rw [shockExtend,ite_eq_right (not_lt.mpr hx.le)]
    apply (der x hx.le).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    simp [shockExtend,not_lt.mpr hy.le]

end KS.Stability
