import KS.Stability.PhysicalSpace.S1Gain
open Set MeasureTheory
namespace KS.Stability

/-- A nonzero spatial block supported in the physical intersection
forces strictly ordered walls, even when the block touches a wall. -/
theorem intersection_has_width (f : L2) {l r : ℝ} (hf : f ≠ 0)
    (hs : ∀ᵐ x ∂volume, x ∉ Ioo l r → f x=0) : l < r := by
  by_contra h
  have he : Ioo l r=∅ := Ioo_eq_empty_of_le (le_of_not_gt h)
  apply hf
  apply Lp.ext
  filter_upwards [hs,(Lp.coeFn_zero ℂ 2 volume)] with x hx hzero
  exact (hx (by simp [he])).trans hzero.symm

/-- Actual intersection of a finite, fixed collection of affine wall
pairs; no boundary speeds enter the positive lower bound. Parameter y
is the fraction of elapsed time on the chosen physical segment. -/
theorem affine_wall_intersection {ι : Type*} (I : Finset ι) (hI : I.Nonempty)
    (l₀ l₁ r₀ r₁ : ι → ℝ) (f g : L2) (hf : f ≠ 0) (hg : g ≠ 0)
    (hfS : ∀ᵐ x ∂volume, x ∉ Ioo (I.sup' hI l₀) (I.inf' hI r₀) → f x=0)
    (hgS : ∀ᵐ x ∂volume, x ∉ Ioo (I.sup' hI l₁) (I.inf' hI r₁) → g x=0) :
    let ρ := min (I.inf' hI r₀-I.sup' hI l₀) (I.inf' hI r₁-I.sup' hI l₁)
    0 < ρ ∧ ∀ y ∈ Icc (0:ℝ) 1,
      ρ ≤ I.inf' hI (fun i => (1-y)*r₀ i+y*r₁ i)-I.sup' hI (fun i => (1-y)*l₀ i+y*l₁ i) := by
  intro ρ
  have h₀ := intersection_has_width f hf hfS
  have h₁ := intersection_has_width g hg hgS
  refine ⟨lt_min (sub_pos.mpr h₀) (sub_pos.mpr h₁),?_⟩
  intro y hy
  apply le_sub_iff_add_le.mpr
  apply Finset.le_inf'
  intro j hj
  apply (le_sub_iff_add_le').mp
  apply Finset.sup'_le
  intro i hi
  have hl₀ := Finset.le_sup' l₀ hi
  have hr₀ := Finset.inf'_le r₀ hj
  have hl₁ := Finset.le_sup' l₁ hi
  have hr₁ := Finset.inf'_le r₁ hj
  have h₀' : l₀ i+ρ ≤ r₀ j := by linarith only [hl₀,hr₀,min_le_left (I.inf' hI r₀-I.sup' hI l₀) (I.inf' hI r₁-I.sup' hI l₁)]
  have h₁' : l₁ i+ρ ≤ r₁ j := by linarith only [hl₁,hr₁,min_le_right (I.inf' hI r₀-I.sup' hI l₀) (I.inf' hI r₁-I.sup' hI l₁)]
  linarith only [mul_le_mul_of_nonneg_left h₀' (sub_nonneg.mpr hy.2),mul_le_mul_of_nonneg_left h₁' hy.1]

end KS.Stability