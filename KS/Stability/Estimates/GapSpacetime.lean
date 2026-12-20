import KS.Stability.Estimates.EnvelopeWeakSpatial
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Measure.Prod

open Set Filter MeasureTheory
open scoped NNReal Topology

namespace KS.Stability

/-- Translating both feet translates the barycenter and leaves the quadratic penalties fixed. -/
theorem twoFootEnvelope_space_lipschitz {H : ℝ → ℝ} {h L : ℝ} (hh : 0 < h)
    (hLip : ∀ a b, |H a - H b| ≤ L * |a - b|) (x y : ℝ) :
    |twoFootEnvelope H h x - twoFootEnvelope H h y| ≤ L * |x - y| := by
  have hone (x y : ℝ) :
      twoFootEnvelope H h y - twoFootEnvelope H h x ≤ L * |y - x| := by
    obtain ⟨l, r, w, hl, hr, hw₀, hw₁, hx, ha⟩ := twoFootEnvelope_attains hh hLip x
    let d := y - x
    have hy : y = (1 - w) * (l + d) + w * (r + d) := by
      dsimp [d]
      linarith only [hx]
    have hly : l + d ≤ y := by dsimp [d]; linarith only [hl]
    have hyr : y ≤ r + d := by dsimp [d]; linarith only [hr]
    have hcy := twoFootEnvelope_le_action hh hLip hly hyr hw₀ hw₁ hy
    have hleft : H (l + d) - H l ≤ L * |d| := by
      have ht := (le_abs_self (H (l + d) - H l)).trans (hLip (l + d) l)
      rwa [show l + d - l = d by ring] at ht
    have hright : H (r + d) - H r ≤ L * |d| := by
      have ht := (le_abs_self (H (r + d) - H r)).trans (hLip (r + d) r)
      rwa [show r + d - r = d by ring] at ht
    unfold twoFootAction at hcy ha
    rw [show l + d - y = l - x by dsimp [d]; ring,
      show r + d - y = r - x by dsimp [d]; ring] at hcy
    nlinarith only [ha, hcy, mul_le_mul_of_nonneg_left hleft (sub_nonneg.mpr hw₁),
      mul_le_mul_of_nonneg_left hright hw₀]
  refine abs_le.mpr ⟨?_, hone y x⟩
  have hr := hone x y
  rw [abs_sub_comm y x] at hr
  linarith only [hr]

/-- The true height gap, with no exterior time extension. -/
noncomputable def physicalKSHeightGap (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (h t x : ℝ) : ℝ :=
  physicalKSHeight φ₀ hφ t x - twoFootEnvelope (physicalKSHeight φ₀ hφ t) h x

/-- On each compact positive-time rectangle the height gap and envelope are Lipschitz. -/
theorem physicalKSHeightGap_lipschitzOn_rectangle (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {h a b c d : ℝ}
    (hh : 0 < h) (ha : 0 < a) (hab : a ≤ b) :
    ∃ M : ℝ≥0, LipschitzOnWith M (fun p : ℝ × ℝ => physicalKSHeightGap φ₀ hφ h p.1 p.2)
      (Icc a b ×ˢ Icc c d) := by
  let H := physicalKSHeight φ₀ hφ
  let C := fun t => twoFootEnvelope (H t) h
  have ha' : 0 < a / 2 := half_pos ha
  have hab' : a / 2 ≤ b + 1 := by linarith only [ha, hab]
  obtain ⟨L, hL₀, hL⟩ := physicalKSHeight_space_lipschitz_on φ₀ hφ ha' hab'
  have hbox : Icc a b ⊆ Ioo (a / 2) (b + 1) := by
    intro t ht
    exact ⟨(half_lt_self ha).trans_le ht.1, ht.2.trans_lt (by linarith)⟩
  have hLs (t : ℝ) (ht : t ∈ Ioo (a / 2) (b + 1)) := hL t ⟨ht.1.le, ht.2.le⟩
  obtain ⟨K, hK⟩ := physicalKSHeight_time_lipschitz_on_box φ₀ hφ
    (t₁ := b + 1) (x₀ := c - 4 * h * L) (x₁ := d + 4 * h * L) ha'
  have he : 0 ≤ 4 * h * L := by positivity
  have htime (x : ℝ) (hx : x ∈ Icc c d) :
      LipschitzOnWith K (fun t => C t x) (Ioo (a / 2) (b + 1)) := by
    apply twoFootEnvelope_lipschitzOn_time hh hLs
    intro y hy
    exact hK y ⟨by linarith only [hx.1, hy.1], by linarith only [hx.2, hy.2]⟩
  let M : ℝ≥0 := ⟨2 * ((K : ℝ) + L), by positivity⟩
  refine ⟨M, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro p hp q hq
  have htp := hbox hp.1
  have htq := hbox hq.1
  have hHs := hLs p.1 htp p.2 q.2
  have hCs := twoFootEnvelope_space_lipschitz hh (hLs p.1 htp) p.2 q.2
  have hKq := hK q.2 ⟨by linarith only [hq.2.1, he], by linarith only [hq.2.2, he]⟩
  have hHt := hKq.dist_le_mul p.1 htp q.1 htq
  have hCt := (htime q.2 hq.2).dist_le_mul p.1 htp q.1 htq
  rw [Real.dist_eq, Real.dist_eq] at hHt hCt
  have hT := mul_le_mul_of_nonneg_left
    (le_max_left |p.1 - q.1| |p.2 - q.2|) (show 0 ≤ (K : ℝ) from K.property)
  have hX := mul_le_mul_of_nonneg_left (le_max_right |p.1 - q.1| |p.2 - q.2|) hL₀
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  change |(H p.1 p.2 - C p.1 p.2) - (H q.1 q.2 - C q.1 q.2)| ≤
    2 * ((K : ℝ) + L) * max |p.1 - q.1| |p.2 - q.2|
  rw [show (H p.1 p.2 - C p.1 p.2) - (H q.1 q.2 - C q.1 q.2) =
    ((H p.1 p.2 - H p.1 q.2) + (H p.1 q.2 - H q.1 q.2)) -
      ((C p.1 p.2 - C p.1 q.2) + (C p.1 q.2 - C q.1 q.2)) by ring]
  have hsumH := abs_add_le (H p.1 p.2 - H p.1 q.2) (H p.1 q.2 - H q.1 q.2)
  have hsumC := abs_add_le (C p.1 p.2 - C p.1 q.2) (C p.1 q.2 - C q.1 q.2)
  apply (abs_sub _ _).trans
  change |H p.1 p.2 - H p.1 q.2| ≤ L * |p.2 - q.2| at hHs
  change |C p.1 p.2 - C p.1 q.2| ≤ L * |p.2 - q.2| at hCs
  change |H p.1 q.2 - H q.1 q.2| ≤ (K : ℝ) * |p.1 - q.1| at hHt
  linarith only [hsumH, hsumC, hHs, hCs, hHt, hCt, hT, hX]

theorem physicalKSHeightGap_continuousOn_positive (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {h : ℝ} (hh : 0 < h) :
    ContinuousOn (fun p : ℝ × ℝ => physicalKSHeightGap φ₀ hφ h p.1 p.2)
      (Ioi (0 : ℝ) ×ˢ univ) := by
  intro p hp
  have ht : 0 < p.1 := hp.1
  obtain ⟨M, hM⟩ := physicalKSHeightGap_lipschitzOn_rectangle φ₀ hφ
    (c := p.2 - 1) (d := p.2 + 1) hh (half_pos ht)
    (show p.1 / 2 ≤ p.1 + 1 by linarith only [ht])
  have hn : Icc (p.1 / 2) (p.1 + 1) ×ˢ Icc (p.2 - 1) (p.2 + 1) ∈ nhds p := by
    exact prod_mem_nhds (Icc_mem_nhds (half_lt_self ht) (by linarith))
      (Icc_mem_nhds (by linarith) (by linarith))
  exact (hM.continuousOn.continuousAt hn).continuousWithinAt

/-- Clamping is used only to apply parameterized Borel differentiability on the full plane. -/
noncomputable def clampedPhysicalKSHeightGap (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (h : ℝ) {a b : ℝ} (hab : a ≤ b)
    (x t : ℝ) : ℝ :=
  physicalKSHeightGap φ₀ hφ h (Set.projIcc a b hab t) x

theorem clampedPhysicalKSHeightGap_continuous (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {h a b : ℝ}
    (hh : 0 < h) (ha : 0 < a) (hab : a ≤ b) :
    Continuous (Function.uncurry (clampedPhysicalKSHeightGap φ₀ hφ h hab)) := by
  let f : ℝ × ℝ → ℝ × ℝ := fun p => (Set.projIcc a b hab p.2, p.1)
  have hf : Continuous f :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)).prodMk continuous_fst
  change Continuous ((fun p : ℝ × ℝ => physicalKSHeightGap φ₀ hφ h p.1 p.2) ∘ f)
  exact (physicalKSHeightGap_continuousOn_positive φ₀ hφ hh).comp_continuous hf
    (fun p => ⟨ha.trans_le (Set.projIcc a b hab p.2).property.1, mem_univ _⟩)

private theorem clampedPhysicalKSHeightGap_eventuallyEq (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (h x : ℝ) {a b t : ℝ}
    (hab : a ≤ b) (ht : t ∈ Ioo a b) :
    clampedPhysicalKSHeightGap φ₀ hφ h hab x =ᶠ[nhds t]
      (fun s => physicalKSHeightGap φ₀ hφ h s x) := by
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  unfold clampedPhysicalKSHeightGap
  rw [Set.projIcc_of_mem hab ⟨hs.1.le, hs.2.le⟩]

theorem physicalKSHeightGap_ae_time_differentiable_fixed_x (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {h a b : ℝ}
    (hh : 0 < h) (ha : 0 < a) (hab : a ≤ b) (x : ℝ) :
    ∀ᵐ t : ℝ, t ∈ Ioo a b → DifferentiableAt ℝ (fun s => physicalKSHeightGap φ₀ hφ h s x) t := by
  obtain ⟨L, _, hL⟩ := physicalKSHeight_space_lipschitz_on φ₀ hφ ha hab
  obtain ⟨K, hK⟩ := physicalKSHeight_time_lipschitz_on_box φ₀ hφ
    (t₁ := b) (x₀ := x - 4 * h * L) (x₁ := x + 4 * h * L) ha
  filter_upwards [twoFootEnvelope_ae_differentiableAt_time (K := K) (L := L) hh
    (fun s hs => hL s ⟨hs.1.le, hs.2.le⟩) hK] with t ht
  intro hmem
  have hH := (physicalKSHeight_derivative_laws φ₀ hφ (ha.trans hmem.1) x).2
  exact hH.differentiableAt.sub (ht hmem)

theorem physicalKSHeightGap_ae_prod_time_differentiable (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {h a b : ℝ}
    (hh : 0 < h) (ha : 0 < a) (hab : a ≤ b) :
    ∀ᵐ p ∂(volume.prod volume : Measure (ℝ × ℝ)), p.1 ∈ Ioo a b →
      DifferentiableAt ℝ (fun s => physicalKSHeightGap φ₀ hφ h s p.2) p.1 := by
  let D := clampedPhysicalKSHeightGap φ₀ hφ h hab
  have hdiffSet : MeasurableSet {p : ℝ × ℝ | DifferentiableAt ℝ (D p.1) p.2} :=
    measurableSet_of_differentiableAt_with_param ℝ
      (clampedPhysicalKSHeightGap_continuous φ₀ hφ hh ha hab)
  have hs : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioo a b →
      DifferentiableAt ℝ (D p.1) p.2} := by
    classical
    have hn : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioo a b} := measurable_snd measurableSet_Ioo
    convert hn.compl.union hdiffSet using 1
    ext p
    change (p.2 ∈ Ioo a b → DifferentiableAt ℝ (D p.1) p.2) ↔ _
    change (p.2 ∈ Ioo a b → DifferentiableAt ℝ (D p.1) p.2) ↔
      p.2 ∉ Ioo a b ∨ DifferentiableAt ℝ (D p.1) p.2
    constructor
    · intro hh'
      by_cases hm : p.2 ∈ Ioo a b
      · exact Or.inr (hh' hm)
      · exact Or.inl hm
    · intro hh' hm
      exact hh'.resolve_left (fun hn' => hn' hm)
  have hprod : ∀ᵐ p ∂(volume.prod volume : Measure (ℝ × ℝ)), p.2 ∈ Ioo a b →
      DifferentiableAt ℝ (D p.1) p.2 := by
    apply (Measure.ae_prod_iff_ae_ae hs).2
    filter_upwards [] with x
    filter_upwards [physicalKSHeightGap_ae_time_differentiable_fixed_x φ₀ hφ hh ha hab x]
      with t ht
    intro hmem
    exact ((ht hmem).hasDerivAt.congr_of_eventuallyEq
      (clampedPhysicalKSHeightGap_eventuallyEq φ₀ hφ h x hab hmem)).differentiableAt
  filter_upwards [(Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae hprod] with p hp
  intro hmem
  exact ((hp hmem).hasDerivAt.congr_of_eventuallyEq
    (clampedPhysicalKSHeightGap_eventuallyEq φ₀ hφ h p.2 hab hmem).symm).differentiableAt

theorem physicalKSHeightGap_time_deriv_eq_zero_of_contact (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {h t x : ℝ}
    (hh : 0 < h) (ht : 0 < t) (hc : physicalKSHeightGap φ₀ hφ h t x = 0)
    (hd : DifferentiableAt ℝ (fun s => physicalKSHeightGap φ₀ hφ h s x) t) :
    deriv (fun s => physicalKSHeightGap φ₀ hφ h s x) t = 0 := by
  obtain ⟨L, _, hL⟩ := physicalKSHeight_space_lipschitz_on φ₀ hφ (half_pos ht)
    (show t / 2 ≤ t + 1 by linarith only [ht])
  have hmin : IsLocalMin (fun s => physicalKSHeightGap φ₀ hφ h s x) t := by
    filter_upwards [Ioo_mem_nhds (half_lt_self ht) (show t < t + 1 by linarith)] with s hs
    rw [hc]
    exact (twoFootEnvelope_gap_bound hh (hL s ⟨hs.1.le, hs.2.le⟩) x).1
  exact hmin.hasDerivAt_eq_zero hd.hasDerivAt

end KS.Stability
