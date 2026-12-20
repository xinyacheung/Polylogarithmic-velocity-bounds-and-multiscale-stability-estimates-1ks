import KS.Stability.PhysicalSpace.ConjugationForm

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology

namespace KS.Stability

/-- Extend only the weight, affinely outside the test interval. The
extension retains the exact first derivative and its Lipschitz bound
even at both clamped ends. -/
theorem affine_extension_of_local_spatial_weight {F D : ℝ → ℝ} {a b : ℝ} {K : NNReal}
    (hab : a < b) (hD : ∀ x ∈ Icc a b, HasDerivAt F (D x) x)
    (hL : LipschitzOnWith K D (Icc a b)) :
    ∃ B : ℝ → ℝ, EqOn B F (Icc a b) ∧ Differentiable ℝ B ∧
      EqOn (deriv B) D (Icc a b) ∧ LipschitzWith K (deriv B) := by
  let L := fun x => F a+(x-a)*D a
  let R := fun x => F b+(x-b)*D b
  let B := fun x => if x<a then L x else if b<x then R x else F x
  let π := fun x => projIcc a b hab.le x
  have hL₁ (x : ℝ) : HasDerivAt L (D a) x := by
    simpa only [id_eq,one_mul] using ((((hasDerivAt_id x).sub_const a).mul_const (D a)).const_add (F a))
  have hR₁ (x : ℝ) : HasDerivAt R (D b) x := by
    simpa only [id_eq,one_mul] using ((((hasDerivAt_id x).sub_const b).mul_const (D b)).const_add (F b))
  have hMid : EqOn B F (Icc a b) := fun x hx => by dsimp [B]; rw [ite_eq_right hx.1.not_gt,ite_eq_right hx.2.not_gt]
  have hLeft : EqOn B L (Iic a) := by
    intro x hx
    rcases lt_or_eq_of_le (show x ≤ a from hx) with h|heq
    · exact ite_eq_left h
    · subst x
      rw [hMid (left_mem_Icc.mpr hab.le)]
      dsimp [L]; ring
  have hRight : EqOn B R (Ici b) := by
    intro x hx
    rcases lt_or_eq_of_le (show b ≤ x from hx) with h|heq
    · dsimp [B]
      rw [ite_eq_right (not_lt_of_ge (hab.le.trans hx)),ite_eq_left h]
    · subst x
      rw [hMid (right_mem_Icc.mpr hab.le)]
      dsimp [R]; ring
  have haD : HasDerivAt B (D a) a := by
    have H₁ : HasDerivWithinAt B (D a) (Iic a) a :=
      (hL₁ a).hasDerivWithinAt.congr_of_mem hLeft (mem_Iic.mpr le_rfl)
    have H₂ : HasDerivWithinAt B (D a) (Icc a b) a :=
      (hD a (left_mem_Icc.mpr hab.le)).hasDerivWithinAt.congr_of_mem hMid (left_mem_Icc.mpr hab.le)
    apply (H₁.union H₂).hasDerivAt
    filter_upwards [Iio_mem_nhds hab] with x hx
    exact (le_total x a).elim Or.inl (fun h => Or.inr ⟨h,hx.le⟩)
  have hbD : HasDerivAt B (D b) b := by
    have H₁ : HasDerivWithinAt B (D b) (Icc a b) b :=
      (hD b (right_mem_Icc.mpr hab.le)).hasDerivWithinAt.congr_of_mem hMid (right_mem_Icc.mpr hab.le)
    have H₂ : HasDerivWithinAt B (D b) (Ici b) b :=
      (hR₁ b).hasDerivWithinAt.congr_of_mem hRight (mem_Ici.mpr le_rfl)
    apply (H₁.union H₂).hasDerivAt
    filter_upwards [Ioi_mem_nhds hab] with x hx
    exact (le_total x b).elim (fun h => Or.inl ⟨hx.le,h⟩) Or.inr
  have hDB (x : ℝ) : HasDerivAt B (D (π x)) x := by
    rcases lt_trichotomy x a with h|heq|h
    · have hπ : (π x : ℝ)=a := congrArg Subtype.val (projIcc_of_le_left hab.le h.le)
      rw [hπ]
      exact (hL₁ x).congr_of_eventuallyEq ((show ∀ᶠ y in 𝓝 x, y ∈ Iio a from Iio_mem_nhds h).mono fun y hy => hLeft (mem_Iic.mpr (mem_Iio.mp hy).le))
    · subst x
      have hπ : (π a : ℝ)=a := congrArg Subtype.val (projIcc_left hab.le)
      rw [hπ]
      exact haD
    rcases lt_trichotomy x b with h'|heq|h'
    · have hx : x ∈ Icc a b := ⟨h.le,h'.le⟩
      have hπ : (π x : ℝ)=x := congrArg Subtype.val (projIcc_of_mem hab.le hx)
      rw [hπ]
      exact (hD x hx).congr_of_eventuallyEq
        ((show ∀ᶠ y in 𝓝 x, y ∈ Ioo a b from Ioo_mem_nhds h h').mono fun y hy => hMid ⟨hy.1.le,hy.2.le⟩)
    · subst x
      have hπ : (π b : ℝ)=b := congrArg Subtype.val (projIcc_right hab.le)
      rw [hπ]
      exact hbD
    · have hπ : (π x : ℝ)=b := congrArg Subtype.val (projIcc_of_right_le hab.le h'.le)
      rw [hπ]
      exact (hR₁ x).congr_of_eventuallyEq ((show ∀ᶠ y in 𝓝 x, y ∈ Ioi b from Ioi_mem_nhds h').mono fun y hy => hRight (mem_Ici.mpr (mem_Ioi.mp hy).le))
  have hderiv : deriv B = fun x => D (π x) := funext fun x => (hDB x).deriv
  refine ⟨B,hMid,fun x => (hDB x).differentiableAt,?_,?_⟩
  · intro x hx
    rw [hderiv]
    have hπ : (π x : ℝ)=x := congrArg Subtype.val (projIcc_of_mem hab.le hx)
    change D (π x)=D x
    rw [hπ]
  · rw [hderiv]
    exact LipschitzWith.of_dist_le_mul fun x y =>
      (hL.dist_le_mul _ (π x).property _ (π y).property).trans
        (mul_le_mul_of_nonneg_left (by simpa only [NNReal.coe_one,one_mul,Subtype.dist_eq] using
          (LipschitzWith.projIcc hab.le).dist_le_mul x y) K.coe_nonneg)


end KS.Stability
