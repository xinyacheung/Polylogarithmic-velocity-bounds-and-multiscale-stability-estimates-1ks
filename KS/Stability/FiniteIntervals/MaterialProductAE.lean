import KS.Stability.FiniteIntervals.MaterialMatchedGeometry
import Mathlib.Analysis.Calculus.FDeriv.Measurable

open Set Filter MeasureTheory
open scoped NNReal Topology

namespace KS.Stability

/-- On the real double-buffered interior, the same finite material
law holds on a product-a.e. set. The endpoint error uses the two
measurable true feet, and all derivatives are of the same clipped
representative, which agrees locally with the physical finite gap. -/
theorem finiteTwoFoot_ae_prod_signed_material {H U e : ℝ → ℝ → ℝ}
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
      z ∈ Ioo a b ×ˢ Ioo c d → 0 < f z →
        Dₜ z+U z.1 z.2*Dₓ z =
          e z.1 z.2-e_c z+finiteClippedEnvelopeGeometry H hab huv h z+(Dₓ z)^2/2 := by
  dsimp only
  let f := finiteClippedEnvelopeGap H hab huv h
  let l := fun z : ℝ × ℝ => z.2-gapRayLength f (-1) z
  let r := fun z : ℝ × ℝ => z.2+gapRayLength f 1 z
  let w := fun z : ℝ × ℝ => (z.2-l z)/(r z-l z)
  let e_c := fun z : ℝ × ℝ => (1-w z)*e z.1 (l z)+w z*e z.1 (r z)
  let Dₜ := fun z : ℝ × ℝ => deriv (fun s => f (s,z.2)) z.1
  let Dₓ := fun z : ℝ × ℝ => deriv (fun y => f (z.1,y)) z.2
  obtain ⟨hc,hl,hr⟩ := finiteClippedEnvelopeRays_measurable H hab huv hh hTime hLip
  have hL₀ : 0 < (L : ℝ) := hL
  have hml : Measurable l := measurable_snd.sub hl
  have hmr : Measurable r := measurable_snd.add hr
  have hmw : Measurable w := (measurable_snd.sub hml).div (hmr.sub hml)
  have hec : Measurable e_c :=
    ((measurable_const.sub hmw).mul (he.comp (measurable_fst.prodMk hml))).add
      (hmw.mul (he.comp (measurable_fst.prodMk hmr)))
  have hDx : Measurable Dₓ := by
    apply measurable_deriv_with_param (f := fun t x => f (t,x))
    exact hc.congr (by rintro ⟨t,x⟩; rfl)
  have hDt : Measurable Dₜ := by
    have H := measurable_deriv_with_param (f := fun x t => f (t,x))
      ((hc.comp continuous_swap).congr (by rintro ⟨t,x⟩; rfl))
    exact H.comp measurable_swap
  let left := fun z : ℝ × ℝ => Dₜ z+U z.1 z.2*Dₓ z
  let right := fun z : ℝ × ℝ =>
    e z.1 z.2-e_c z+finiteClippedEnvelopeGeometry H hab huv h z+(Dₓ z)^2/2
  have hleft : Measurable left := hDt.add (hU.mul hDx)
  have hright : Measurable right :=
    ((he.sub hec).add ((hl.mul hr).div_const _)).add ((hDx.pow_const 2).div_const _)
  let A := (Ioo a b ×ˢ Ioo c d) ∩ f ⁻¹' Ioi (0 : ℝ)
  have hA : MeasurableSet A := (measurableSet_Ioo.prod measurableSet_Ioo).inter (hc.measurable measurableSet_Ioi)
  have hSet : MeasurableSet {z : ℝ × ℝ | z.swap ∈ A → left z.swap = right z.swap} := by
    classical
    have H := (measurable_swap hA).compl.union
      (measurableSet_eq_fun (hleft.comp measurable_swap) (hright.comp measurable_swap))
    convert H using 1
    ext z
    exact imp_iff_not_or
  have HProd : ∀ᵐ z ∂(volume.prod volume : Measure (ℝ × ℝ)),
      z.swap ∈ A → left z.swap = right z.swap := by
    apply (Measure.ae_prod_iff_ae_ae hSet).2
    filter_upwards [] with x
    by_cases hx : x ∈ Ioo c d
    · have hM := finiteTwoFoot_ae_material_at_fixed_point huv hh hL₀ (hInner hx)
        (fun t ht => hLip t ⟨ht.1.le,ht.2.le⟩)
        (fun y hy => (hTime y hy).mono Ioo_subset_Icc_self) hH hX
      filter_upwards [hM] with t ht
      intro hAt
      have ht₀ : t ∈ Ioo a b := hAt.1.1
      have hB := hInner hx
      have hg : 0 < H t x-twoFootEnvelopeIn (H t) h u v x := by
        have E := finiteClippedEnvelopeGap_eq_buffer hab huv hh L.coe_nonneg
          (show t ∈ Icc a b from ⟨ht₀.1.le,ht₀.2.le⟩) ⟨hB.1.le,hB.2.le⟩
          (hLip t ⟨ht₀.1.le,ht₀.2.le⟩)
        have hP : 0 < finiteClippedEnvelopeGap H hab huv h (t,x) := hAt.2
        rwa [E] at hP
      obtain ⟨l',r',C,p,hlI,hrI,hlx,hxr,hcl,hcr,hall,ht',hx',hm⟩ := ht ht₀ hg
      let z := (t,x)
      obtain ⟨hL',hR'⟩ := finiteClippedEnvelopeRays_eq_actual_feet hab huv hh hL₀
        (show t ∈ Icc a b from ⟨ht₀.1.le,ht₀.2.le⟩) (hBuf x hx)
        (hLip t ⟨ht₀.1.le,ht₀.2.le⟩) hlx hxr hcl hcr hall
      have hle : l z = l' := by change x-gapRayLength f (-1) (t,x) = _; rw [hL']; ring
      have hre : r z = r' := by change x+gapRayLength f 1 (t,x) = _; rw [hR']; ring
      have hw : w z = (x-l')/(r'-l') := by change (x-l z)/(r z-l z) = _; rw [hle,hre]
      have hG := finiteClippedEnvelopeGeometry_eq_actual_feet hab huv hh hL₀
        (show t ∈ Icc a b from ⟨ht₀.1.le,ht₀.2.le⟩) (hBuf x hx)
        (hLip t ⟨ht₀.1.le,ht₀.2.le⟩) hlx hxr hcl hcr hall
      have htN : ∀ᶠ σ in 𝓝 t, σ ∈ Ioo a b := Ioo_mem_nhds ht₀.1 ht₀.2
      have hxN : ∀ᶠ y in 𝓝 x, y ∈ Ioo c d := Ioo_mem_nhds hx.1 hx.2
      have hdt : Dₜ z = e t x-(U t x)^2/2-C :=
        (ht'.congr_of_eventuallyEq (htN.mono fun σ hσ => finiteClippedEnvelopeGap_eq_buffer hab huv hh
          L.coe_nonneg ⟨hσ.1.le,hσ.2.le⟩ ⟨hB.1.le,hB.2.le⟩
          (hLip σ ⟨hσ.1.le,hσ.2.le⟩))).deriv
      have hdx : Dₓ z = U t x-p :=
        (hx'.congr_of_eventuallyEq (hxN.mono fun y hy => finiteClippedEnvelopeGap_eq_buffer hab huv hh
          L.coe_nonneg ⟨ht₀.1.le,ht₀.2.le⟩ ⟨(hInner hy).1.le,(hInner hy).2.le⟩
          (hLip t ⟨ht₀.1.le,ht₀.2.le⟩))).deriv
      change left z = right z
      change Dₜ z+U t x*Dₓ z =
        e t x-((1-w z)*e t (l z)+w z*e t (r z))+finiteClippedEnvelopeGeometry H hab huv h z+(Dₓ z)^2/2
      rw [hdt,hdx,hle,hre,hw,hG]
      exact hm
    · filter_upwards [] with t
      intro hAt
      exact False.elim (hx hAt.1.2)
  filter_upwards [(Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae HProd] with p hp
  intro hi hP
  exact hp ⟨hi,hP⟩


end KS.Stability
