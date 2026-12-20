import KS.Stability.Estimates.GapEndpoints
import KS.Stability.Estimates.GapSpatialPartition

open Set Filter MeasureTheory
open scoped Topology

namespace KS.Stability

/-- Comparison error along the true chord, with its contact value defined without division. -/
noncomputable def physicalKSFootError (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (h : ℝ) {a b : ℝ} (hab : a ≤ b)
    (p : ℝ × ℝ) : ℝ :=
  let l := physicalKSLeftFoot φ₀ hφ h hab p
  let r := physicalKSRightFoot φ₀ hφ h hab p
  let e := physicalKSHeightLinearTerm φ₀ hφ (Set.projIcc a b hab p.1)
  if l < r then
    (1 - (p.2 - l) / (r - l)) * e l + ((p.2 - l) / (r - l)) * e r
  else e p.2

noncomputable def physicalKSFootGeometry (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (h : ℝ) {a b : ℝ} (hab : a ≤ b)
    (p : ℝ × ℝ) : ℝ :=
  (p.2 - physicalKSLeftFoot φ₀ hφ h hab p) *
    (physicalKSRightFoot φ₀ hφ h hab p - p.2) / (2 * h ^ 2)

theorem physicalKSFootGeometry_measurable (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {h a b : ℝ}
    (hh : 0 < h) (ha : 0 < a) (hab : a ≤ b) :
    Measurable (physicalKSFootGeometry φ₀ hφ h hab) := by
  obtain ⟨hl, hr⟩ := physicalKSFeet_measurable φ₀ hφ hh ha hab
  exact ((measurable_snd.sub hl).mul (hr.sub measurable_snd)).div_const _

theorem physicalKSHeightLinearTerm_continuousOn_positive (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) :
    ContinuousOn (fun p : ℝ × ℝ => physicalKSHeightLinearTerm φ₀ hφ p.1 p.2)
      (Ioi (0 : ℝ) ×ˢ univ) := by
  exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
    ((continuousOn_iteratedDeriv_globalHeightRepresentativeTime_joint φ₀ hφ 2 (by norm_num)).add
      (continuousOn_iteratedDeriv_globalHeightRepresentativeTime_joint φ₀ hφ 4 le_rfl)))

theorem physicalKSFootError_measurable (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {h a b : ℝ}
    (hh : 0 < h) (ha : 0 < a) (hab : a ≤ b) :
    Measurable (physicalKSFootError φ₀ hφ h hab) := by
  let l := physicalKSLeftFoot φ₀ hφ h hab
  let r := physicalKSRightFoot φ₀ hφ h hab
  let e := fun p : ℝ × ℝ => physicalKSHeightLinearTerm φ₀ hφ (Set.projIcc a b hab p.1) p.2
  let f : ℝ × ℝ → ℝ × ℝ := fun p => (Set.projIcc a b hab p.1, p.2)
  have hf : Continuous f :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd
  have hc : Continuous e := by
    change Continuous ((fun p : ℝ × ℝ => physicalKSHeightLinearTerm φ₀ hφ p.1 p.2) ∘ f)
    exact (physicalKSHeightLinearTerm_continuousOn_positive φ₀ hφ).comp_continuous hf
      (fun p => ⟨ha.trans_le (Set.projIcc a b hab p.1).property.1, mem_univ _⟩)
  obtain ⟨hl, hr⟩ := physicalKSFeet_measurable φ₀ hφ hh ha hab
  have hL : Measurable (fun p : ℝ × ℝ => e (p.1, l p)) :=
    hc.measurable.comp (measurable_fst.prodMk hl)
  have hR : Measurable (fun p : ℝ × ℝ => e (p.1, r p)) :=
    hc.measurable.comp (measurable_fst.prodMk hr)
  have hw : Measurable (fun p : ℝ × ℝ => (p.2 - l p) / (r p - l p)) :=
    (measurable_snd.sub hl).div (hr.sub hl)
  exact Measurable.ite (measurableSet_lt hl hr) (((measurable_const.sub hw).mul hL).add (hw.mul hR)) hc.measurable

/-- Material transport on the product measure, with actual measurable branch coefficients. -/
theorem physicalKSHeightGap_material_ae_prod (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {h a b : ℝ}
    (hh : 0 < h) (ha : 0 < a) (hab : a ≤ b) :
    let Δ := physicalKSHeightGap φ₀ hφ h
    let e := physicalKSHeightLinearTerm φ₀ hφ
    let U := physicalKSHeightSlope φ₀ hφ
    ∀ᵐ p ∂(volume.prod volume : Measure (ℝ × ℝ)), p.1 ∈ Ioo a b →
      deriv (fun s => Δ s p.2) p.1 + U p.1 p.2 * deriv (Δ p.1) p.2 =
        e p.1 p.2 - physicalKSFootError φ₀ hφ h hab p + physicalKSFootGeometry φ₀ hφ h hab p +
          (deriv (Δ p.1) p.2) ^ 2 / 2 := by
  dsimp only
  let H := physicalKSHeight φ₀ hφ
  let U := physicalKSHeightSlope φ₀ hφ
  let e := physicalKSHeightLinearTerm φ₀ hφ
  let C := fun t => twoFootEnvelope (H t) h
  let Δ := physicalKSHeightGap φ₀ hφ h
  obtain ⟨L, _, hL⟩ := physicalKSHeight_space_lipschitz_on φ₀ hφ ha hab
  filter_upwards [physicalKSHeightGap_ae_prod_time_differentiable φ₀ hφ hh ha hab] with p hp
  intro ht
  rcases p with ⟨t, x⟩
  have htI : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
  have hpos : 0 < t := ha.trans ht.1
  have hLip := hL t htI
  have hX (y : ℝ) := (physicalKSHeight_derivative_laws φ₀ hφ hpos y).1
  have hT (y : ℝ) := (physicalKSHeight_derivative_laws φ₀ hφ hpos y).2
  change deriv (fun s => Δ s x) t + U t x * deriv (Δ t) x =
    e t x - physicalKSFootError φ₀ hφ h hab (t, x) + physicalKSFootGeometry φ₀ hφ h hab (t, x) +
      (deriv (Δ t) x) ^ 2 / 2
  have hn : C t x ≤ H t x := sub_nonneg.mp (twoFootEnvelope_gap_bound hh hLip x).1
  rcases lt_or_eq_of_le hn with hs | hs
  · obtain ⟨l, r, hl, hr, hcl, hcr, hall, hatt⟩ :=
      twoFootEnvelope_gap_component_feet hh hLip hX hs
    have hlocal : ∀ᶠ s in nhds t, ∀ y z, |H s y - H s z| ≤ L * |y - z| := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hst using hL s ⟨hst.1.le, hst.2.le⟩
    have hc : HasDerivAt (fun s => C s x)
        (e t x - U t x ^ 2 / 2 - deriv (fun s => Δ s x) t) t := by
      apply ((hT x).fun_sub (hp ht).hasDerivAt).congr_of_eventuallyEq
      exact Eventually.of_forall fun s => by
        change C s x = H s x - Δ s x
        unfold Δ physicalKSHeightGap C H
        ring
    have hspace := twoFootEnvelope_hasDerivAt_of_interior_feet hh hLip hl hr hatt
    obtain ⟨hdt, hdx, hmat⟩ :=
      twoFootEnvelope_material_identity hh hlocal hl hr hatt hc hspace hT hX
    obtain ⟨hle, hre⟩ := physicalKSFeet_eq_component φ₀ hφ hab htI hl.le hr.le
      (sub_eq_zero.mpr hcl.symm) (sub_eq_zero.mpr hcr.symm)
      (fun _ hy => sub_pos.mpr (hall _ hy)) (Or.inl ⟨hl, hr⟩)
    unfold physicalKSFootError physicalKSFootGeometry
    rw [hle, hre, Set.projIcc_of_mem hab htI, ite_eq_left (hl.trans hr)]
    have hDx : deriv (Δ t) x =
        U t x - (liftedChordSlope (H t) h l r - x / h) := hdx.deriv
    rw [hDx]
    dsimp only [e, U, H] at hmat ⊢
    linarith only [hmat]
  · have hz : Δ t x = 0 := sub_eq_zero.mpr hs.symm
    have hdt := physicalKSHeightGap_time_deriv_eq_zero_of_contact φ₀ hφ hh hpos hz (hp ht)
    have hdx : deriv (Δ t) x = 0 := by
      have hd := (hX x).fun_sub (twoFootEnvelope_contact_hasDerivAt hh hLip hs (hX x))
      exact hd.deriv.trans (sub_self _)
    obtain ⟨hle, hre⟩ := physicalKSFeet_eq_component φ₀ hφ hab htI le_rfl le_rfl hz hz
      (fun y hy => (lt_irrefl x (hy.1.trans hy.2)).elim) (Or.inr ⟨rfl, rfl⟩)
    unfold physicalKSFootError physicalKSFootGeometry
    rw [hle, hre, Set.projIcc_of_mem hab htI, ite_eq_right (lt_irrefl x)] 
    change deriv (fun s => Δ s x) t = 0 at hdt
    simp [hdt, hdx, e]

/-- The spatial weak integration by parts with the explicit gap/contact coefficient. -/
theorem physicalKSHeightGap_spatial_weak_partition (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {h t : ℝ} (hh : 0 < h) (ht : 0 < t)
    (a b : ℝ) (ψ : ℝ → ℝ) (hψ : AbsolutelyContinuousOnInterval ψ a b) :
    let Δ := fun x => physicalKSHeightGap φ₀ hφ h t x
    let U := physicalKSHeightSlope φ₀ hφ t
    let g := fun x => if 0 < Δ x then deriv U x + 1 / h else 0
    IntervalIntegrable (fun x => g x * ψ x) volume a b ∧
      (∫ x in a..b, deriv Δ x * deriv ψ x) =
        deriv Δ b * ψ b - deriv Δ a * ψ a - ∫ x in a..b, g x * ψ x := by
  dsimp only
  let Δ := fun x => physicalKSHeightGap φ₀ hφ h t x
  let g := fun x => if 0 < Δ x then deriv (physicalKSHeightSlope φ₀ hφ t) x + 1 / h else 0
  obtain ⟨_, _, _, hW⟩ := physicalKSHeight_gap_weak_spatial φ₀ hφ hh ht
  have hae : (fun x => deriv (deriv Δ) x * ψ x) =ᵐ[volume] (fun x => g x * ψ x) := by
    filter_upwards [physicalKSHeightGap_second_deriv_ae_space φ₀ hφ hh ht] with x hx
    exact congrArg (fun s : ℝ => s * ψ x) hx
  refine ⟨((hW a b).2.1.mul_continuousOn hψ.continuousOn).congr_ae (ae_restrict_of_ae hae), ?_⟩
  change (∫ x in a..b, deriv Δ x * deriv ψ x) =
    deriv Δ b * ψ b - deriv Δ a * ψ a - ∫ x in a..b, g x * ψ x
  have hw : (∫ x in a..b, deriv Δ x * deriv ψ x) =
      deriv Δ b * ψ b - deriv Δ a * ψ a - ∫ x in a..b, deriv (deriv Δ) x * ψ x :=
    (hW a b).2.2 ψ hψ
  rw [hw, intervalIntegral.integral_congr_ae (hae.mono fun _ hx _ => hx)]

/-- The true material law can be tested in time at almost every spatial point,
with both temporal trace terms retained. -/
theorem physicalKSHeightGap_time_weak_material (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {h a b : ℝ}
    (hh : 0 < h) (ha : 0 < a) (hab : a ≤ b) :
    let Δ := physicalKSHeightGap φ₀ hφ h
    let e := physicalKSHeightLinearTerm φ₀ hφ
    let U := physicalKSHeightSlope φ₀ hφ
    let R := fun t x => e t x - physicalKSFootError φ₀ hφ h hab (t, x) +
      physicalKSFootGeometry φ₀ hφ h hab (t, x) + (deriv (Δ t) x) ^ 2 / 2 -
        U t x * deriv (Δ t) x
    ∀ᵐ x : ℝ, ∀ ψ : ℝ → ℝ, AbsolutelyContinuousOnInterval ψ a b →
      IntervalIntegrable (fun t => R t x * ψ t) volume a b ∧
      (∫ t in a..b, Δ t x * deriv ψ t) =
        Δ b x * ψ b - Δ a x * ψ a - ∫ t in a..b, R t x * ψ t := by
  dsimp only
  let Δ := physicalKSHeightGap φ₀ hφ h
  have hprod := physicalKSHeightGap_material_ae_prod φ₀ hφ hh ha hab
  have hswap := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae hprod
  filter_upwards [Measure.ae_ae_of_ae_prod hswap] with x hx
  intro ψ hψ
  obtain ⟨M, hM⟩ := physicalKSHeightGap_lipschitzOn_rectangle φ₀ hφ
    (c := x) (d := x) hh ha hab
  have hD : LipschitzOnWith M (fun t => Δ t x) (uIcc a b) := by
    rw [uIcc_of_le hab]
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    simpa only [dist_prod_same_right] using
      hM.dist_le_mul (s, x) ⟨hs, le_rfl, le_rfl⟩ (t, x) ⟨ht, le_rfl, le_rfl⟩
  have hAC := hD.absolutelyContinuousOnInterval
  have hb : ∀ᵐ t : ℝ, t ≠ b := by
    apply ae_iff.mpr
    classical
    simpa only [not_not, ofPred_eq_eq_singleton] using measure_singleton (μ := (volume : Measure ℝ)) b
  have heq : ∀ᵐ t : ℝ, t ∈ uIoc a b →
      deriv (fun s => Δ s x) t * ψ t =
        (physicalKSHeightLinearTerm φ₀ hφ t x - physicalKSFootError φ₀ hφ h hab (t, x) +
          physicalKSFootGeometry φ₀ hφ h hab (t, x) + (deriv (Δ t) x) ^ 2 / 2 -
          physicalKSHeightSlope φ₀ hφ t x * deriv (Δ t) x) * ψ t := by
    filter_upwards [hx, hb] with t hxt htb
    intro hti
    rw [uIoc_of_le hab] at hti
    have hj := hxt ⟨hti.1, lt_of_le_of_ne hti.2 htb⟩
    change deriv (fun s => Δ s x) t + physicalKSHeightSlope φ₀ hφ t x * deriv (Δ t) x =
      physicalKSHeightLinearTerm φ₀ hφ t x - physicalKSFootError φ₀ hφ h hab (t, x) +
        physicalKSFootGeometry φ₀ hφ h hab (t, x) + (deriv (Δ t) x) ^ 2 / 2 at hj
    apply congrArg (fun z : ℝ => z * ψ t)
    linarith only [hj]
  refine ⟨(hAC.intervalIntegrable_deriv.mul_continuousOn hψ.continuousOn).congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 heq), ?_⟩
  rw [hAC.integral_mul_deriv_eq_deriv_mul hψ, intervalIntegral.integral_congr_ae heq]

end KS.Stability
