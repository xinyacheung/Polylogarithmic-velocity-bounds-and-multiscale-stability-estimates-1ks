import KS.Stability.FiniteIntervals.ProtectedHLTime

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology

namespace KS.Stability

/-- At zero age use the true receiver height, never the formal zero-
denominator action. The original positive-age birth value stays fixed. -/
noncomputable def finiteProtectedHLClosedDeficit (H : ℝ → ℝ → ℝ)
    (u v a b x t : ℝ) : ℝ :=
  if t=b then H b x-finiteProtectedHLValue (H a) u v (b-a) x
  else finiteProtectedHLDeficit H u v a b x t

theorem finiteProtectedHLClosedDeficit_initial (H : ℝ → ℝ → ℝ)
    (u v a b x : ℝ) (hab : a<b) :
    finiteProtectedHLClosedDeficit H u v a b x a=0 := by
  simp only [finiteProtectedHLClosedDeficit,ite_eq_right hab.ne,
    finiteProtectedHLDeficit_initial]

theorem finiteProtectedHLClosedDeficit_terminal (H : ℝ → ℝ → ℝ)
    (u v a b x : ℝ) :
    finiteProtectedHLClosedDeficit H u v a b x b=
      H b x-finiteProtectedHLValue (H a) u v (b-a) x := by
  simp [finiteProtectedHLClosedDeficit]

private theorem finiteProtectedHL_terminal_distance {H : ℝ → ℝ → ℝ}
    {u v a b x M K : ℝ} (hab : a<b) (hM : 0≤M) (hx : x∈Icc u v)
    (hS : ∀ t∈Icc a b,∀ y∈Icc u v,∀ z∈Icc u v,|H t y-H t z|≤M*|y-z|)
    (hT : ∀ t∈Icc a b,∀ s∈Icc a b,∀ y∈Icc u v,|H t y-H s y|≤K*|t-s|)
    {s : ℝ} (hs : s∈Ico a b) :
    |(H b x-finiteProtectedHLValue (H a) u v (b-a) x)-
      finiteProtectedHLDeficit H u v a b x s|≤(K+M^2/2)*|b-s| := by
  have hsI : s∈Icc a b := ⟨hs.1,hs.2.le⟩
  have hq := finiteProtectedHLValue_bounds (sub_pos.mpr hs.2) hM hx (hS s hsI)
  have he : |H s x-finiteProtectedHLValue (H s) u v (b-s) x|≤(b-s)*M^2/2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hq.2)]
    linarith only [hq.1]
  calc
    _ = |H b x-finiteProtectedHLValue (H s) u v (b-s) x| := by
      unfold finiteProtectedHLDeficit
      congr 1
      ring
    _ ≤ |H b x-H s x|+|H s x-finiteProtectedHLValue (H s) u v (b-s) x| :=
      abs_sub_le _ _ _
    _ ≤ K*|b-s|+(b-s)*M^2/2 := add_le_add (hT b ⟨hab.le,le_rfl⟩ s hsI x hx) he
    _ = _ := by rw [abs_of_nonneg (sub_nonneg.mpr hs.2.le)]; ring

/-- The actual terminal extension has the same modulus on the full closed
time interval. This is the compact-domain input for an integral barrier. -/
theorem finiteProtectedHLClosedDeficit_lipschitz {H : ℝ → ℝ → ℝ}
    {u v a b x M K : ℝ} (hab : a<b) (hM : 0≤M) (hK : 0≤K) (hx : x∈Icc u v)
    (hS : ∀ t∈Icc a b,∀ y∈Icc u v,∀ z∈Icc u v,|H t y-H t z|≤M*|y-z|)
    (hT : ∀ t∈Icc a b,∀ s∈Icc a b,∀ y∈Icc u v,|H t y-H s y|≤K*|t-s|) :
    LipschitzOnWith ⟨K+M^2/2,by positivity⟩
      (finiteProtectedHLClosedDeficit H u v a b x) (Icc a b) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro t ht s hs
  rw [Real.dist_eq,Real.dist_eq]
  change |finiteProtectedHLClosedDeficit H u v a b x t-
    finiteProtectedHLClosedDeficit H u v a b x s|≤(K+M^2/2)*|t-s|
  rcases lt_or_eq_of_le ht.2 with ht'|rfl <;> rcases lt_or_eq_of_le hs.2 with hs'|rfl
  · simpa only [finiteProtectedHLClosedDeficit,ite_eq_right ht'.ne,ite_eq_right hs'.ne] using
      finiteProtectedHLDeficit_time_bound hM hx
        (fun z hz => hS z ⟨hz.1,hz.2.le⟩)
        (fun z hz w hw => hT z ⟨hz.1,hz.2.le⟩ w ⟨hw.1,hw.2.le⟩) ⟨ht.1,ht'⟩ ⟨hs.1,hs'⟩
  · rw [finiteProtectedHLClosedDeficit_terminal]
    simp only [finiteProtectedHLClosedDeficit,ite_eq_right ht'.ne]
    simpa only [abs_sub_comm] using
      finiteProtectedHL_terminal_distance hab hM hx hS hT ⟨ht.1,ht'⟩
  · rw [finiteProtectedHLClosedDeficit_terminal]
    simp only [finiteProtectedHLClosedDeficit,ite_eq_right hs'.ne]
    exact finiteProtectedHL_terminal_distance hab hM hx hS hT ⟨hs.1,hs'⟩
  · simp only [sub_self,abs_zero,mul_zero,le_refl]


end KS.Stability
