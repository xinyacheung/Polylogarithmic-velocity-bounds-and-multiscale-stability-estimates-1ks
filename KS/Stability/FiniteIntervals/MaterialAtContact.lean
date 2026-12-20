import KS.Stability.FiniteIntervals.MaterialProductAE
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open Set Filter MeasureTheory
open scoped NNReal Topology

namespace KS.Stability

/-- At every zero of the clipped representative, both partial
derivatives and the two measurable ray lengths vanish. This statement
about Lean deriv does not assert differentiability. -/
theorem finiteClippedEnvelopeGap_contact_zero {H : ℝ → ℝ → ℝ}
    {a b u v h L : ℝ} (hab : a ≤ b) (huv : u ≤ v) (hh : 0 < h) (hL : 0 ≤ L)
    (hLip : ∀ t ∈ Icc a b, ∀ x ∈ Icc u v, ∀ y ∈ Icc u v,
      |H t x-H t y| ≤ L*|x-y|) {z : ℝ × ℝ}
    (hContact : finiteClippedEnvelopeGap H hab huv h z = 0) :
    let f := finiteClippedEnvelopeGap H hab huv h
    deriv (fun s => f (s,z.2)) z.1 = 0 ∧ deriv (fun y => f (z.1,y)) z.2 = 0 ∧
      ∀ p : ℝ, gapRayLength f p z = 0 := by
  dsimp only
  let f := finiteClippedEnvelopeGap H hab huv h
  have hn (w : ℝ × ℝ) : 0 ≤ f w :=
    (twoFootEnvelope_gap_bound hh
      (clipped_height_lipschitz huv hL (hLip _ (projIcc a b hab w.1).property)) w.2).1
  have hm₁ : IsLocalMin (fun s => f (s,z.2)) z.1 :=
    Eventually.of_forall fun s => by
      change f (z.1,z.2) ≤ f (s,z.2)
      rw [show f (z.1,z.2) = 0 from hContact]
      exact hn (s,z.2)
  have hm₂ : IsLocalMin (fun y => f (z.1,y)) z.2 :=
    Eventually.of_forall fun y => by
      change f (z.1,z.2) ≤ f (z.1,y)
      rw [show f (z.1,z.2) = 0 from hContact]
      exact hn (z.1,y)
  refine ⟨hm₁.deriv_eq_zero,hm₂.deriv_eq_zero,?_⟩
  intro p
  apply gapRayLength_eq_first_contact (by norm_num : (0 : ℝ) ≤ 0)
  · simpa only [mul_zero,add_zero] using hContact
  · intro y hy
    exact False.elim (not_lt_of_ge hy.1 hy.2)

/-- The same finite material law is valid with the contact set included.
At contact its signed sources and derivatives vanish by the actual gap
representative, so no interface contribution is inserted. -/
theorem finiteTwoFoot_ae_prod_material_including_contact {H U e : ℝ → ℝ → ℝ}
    {a b u v c d h : ℝ} {K L : NNReal} (hab : a ≤ b) (huv : u ≤ v)
    (hh : 0 < h) (hL : 0 < L)
    (hInner : Ioo c d ⊆ Ioo (u+4*h*(L : ℝ)) (v-4*h*(L : ℝ)))
    (hBuf : ∀ x ∈ Ioo c d, ∀ y, |y-x| ≤ 4*h*(L : ℝ) →
      y ∈ Icc (u+4*h*(L : ℝ)) (v-4*h*(L : ℝ)))
    (hLip : ∀ t ∈ Icc a b, ∀ x ∈ Icc u v, ∀ y ∈ Icc u v,
      |H t x-H t y| ≤ (L : ℝ)*|x-y|)
    (hTime : ∀ y ∈ Icc u v, LipschitzOnWith K (fun t => H t y) (Icc a b))
    (hH : ∀ t ∈ Ioo a b, ∀ y ∈ Ioo u v, HasDerivAt (fun s => H s y) (e t y-(U t y)^2/2) t)
    (hX : ∀ t ∈ Ioo a b, ∀ y ∈ Ioo u v, HasDerivAt (H t) (U t y) y)
    (hU : Measurable (Function.uncurry U)) (he : Measurable (Function.uncurry e)) :
    let f := finiteClippedEnvelopeGap H hab huv h
    let l := fun z : ℝ × ℝ => z.2-gapRayLength f (-1) z
    let r := fun z : ℝ × ℝ => z.2+gapRayLength f 1 z
    let w := fun z : ℝ × ℝ => (z.2-l z)/(r z-l z)
    let e_c := fun z : ℝ × ℝ => (1-w z)*e z.1 (l z)+w z*e z.1 (r z)
    let Dₜ := fun z : ℝ × ℝ => deriv (fun s => f (s,z.2)) z.1
    let Dₓ := fun z : ℝ × ℝ => deriv (fun y => f (z.1,y)) z.2
    ∀ᵐ z ∂(volume.prod volume : Measure (ℝ × ℝ)),
      z ∈ Ioo a b ×ˢ Ioo c d →
        Dₜ z+U z.1 z.2*Dₓ z =
          e z.1 z.2-e_c z+finiteClippedEnvelopeGeometry H hab huv h z+(Dₓ z)^2/2 := by
  dsimp only
  let f := finiteClippedEnvelopeGap H hab huv h
  filter_upwards [finiteTwoFoot_ae_prod_signed_material hab huv hh hL hInner hBuf hLip hTime hH hX hU he]
    with z hz hAt
  have hn : 0 ≤ f z :=
    (twoFootEnvelope_gap_bound hh
      (clipped_height_lipschitz huv L.coe_nonneg (hLip _ (projIcc a b hab z.1).property)) z.2).1
  rcases lt_or_eq_of_le hn with hpos|hzero
  · exact hz hAt hpos
  · obtain ⟨ht,hx,hr⟩ := finiteClippedEnvelopeGap_contact_zero hab huv hh L.coe_nonneg hLip hzero.symm
    rw [ht,hx]
    simp [finiteClippedEnvelopeGeometry,hr (-1),hr 1]


end KS.Stability
