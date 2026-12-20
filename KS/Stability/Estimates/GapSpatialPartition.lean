import KS.Stability.Estimates.EnvelopeWeakSpatial
import Mathlib.Topology.Order.LeftRightNhds

open Set Filter MeasureTheory
open scoped NNReal Topology

namespace KS.Stability

/-- On the zero set a differentiable real function has zero derivative almost everywhere.
Right-isolated points are excluded by a countable exceptional set. -/
theorem ae_deriv_zero_on_zeros_of_lipschitz {q : ℝ → ℝ} {B : ℝ≥0}
    (hq : LipschitzWith B q) :
    ∀ᵐ x : ℝ, q x = 0 → deriv q x = 0 := by
  let S := {x | q x = 0}
  let N := {x ∈ S | nhdsWithin x (S ∩ Ioi x) = ⊥}
  have hn : N.Countable := countable_setOfPred_isolated_right_within
  have hnot : ∀ᵐ x : ℝ, x ∉ N := by
    classical
    apply ae_iff.mpr
    simpa only [not_not, ofPred_mem_eq] using hn.measure_zero (volume : Measure ℝ)
  filter_upwards [hnot, hq.ae_differentiableAt_real] with x hx hd
  intro hzero
  have : (nhdsWithin x (S ∩ Ioi x)).NeBot := ⟨fun heq => hx ⟨hzero, heq⟩⟩
  have hmono : nhdsWithin x (S ∩ Ioi x) ≤ nhdsWithin x ({x}ᶜ) :=
    nhdsWithin_mono _ (fun y hy => by simpa using (ne_of_gt hy.2))
  have hlim := hd.hasDerivAt.tendsto_slope.mono_left hmono
  have h0 : Tendsto (slope q x) (nhdsWithin x (S ∩ Ioi x)) (nhds 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy₀ : q y = 0 := hy.1
    simp [slope_def_field, hzero, hy₀]
  exact tendsto_nhds_unique hlim h0

/-- The weak second derivative of the gap is the affine-gap expression on open gaps
and vanishes almost everywhere on the contact set. -/
theorem twoFootEnvelope_gap_second_deriv_ae {H U : ℝ → ℝ} {h L : ℝ}
    (hh : 0 < h) (hLip : ∀ a b, |H a - H b| ≤ L * |a - b|)
    (hU : ∀ y, HasDerivAt H (U y) y) (hDU : Differentiable ℝ U)
    {K : ℝ≥0} (hULip : LipschitzWith K U) :
    let C := twoFootEnvelope H h
    let Δ := fun x => H x - C x
    ∀ᵐ x : ℝ, deriv (deriv Δ) x = (if 0 < Δ x then deriv U x + 1 / h else 0) := by
  classical
  dsimp only
  let C := twoFootEnvelope H h
  let Δ := fun x => H x - C x
  let q := deriv Δ
  have hC := twoFootEnvelope_differentiable hh hLip hU
  have hq (x : ℝ) : q x = U x - deriv C x :=
    ((hU x).fun_sub (hC x).hasDerivAt).deriv
  obtain ⟨hp, _, _⟩ := twoFootEnvelope_deriv_weak_spatial hh hLip hU hULip
  have hLipQ : LipschitzWith (K + max K ⟨h⁻¹, inv_nonneg.mpr hh.le⟩) q := by
    rw [show q = fun x => U x - deriv C x from funext hq]
    exact hULip.sub hp
  filter_upwards [ae_deriv_zero_on_zeros_of_lipschitz hLipQ] with x hx
  change deriv q x = (if 0 < Δ x then deriv U x + 1 / h else 0)
  by_cases hgap : 0 < Δ x
  · rw [ite_eq_left hgap]
    obtain ⟨l, r, hl, hr, hatt⟩ := twoFootEnvelope_interior_feet hh hLip (sub_pos.mp hgap)
    have hp := (twoFootEnvelope_deriv_on_attained_chord hh hLip hU hl hr hatt).2.2
    let p := liftedChordSlope H h l r
    have hline : HasDerivAt (fun y : ℝ => p - y / h) (-(1 / h)) x := by
      simpa only [id_eq, one_div] using (((hasDerivAt_id x).div_const h).const_sub p)
    have hd := (hDU x).hasDerivAt.fun_sub hline
    have hLoc : q =ᶠ[nhds x] (fun y => U y - (p - y / h)) := by
      filter_upwards [Ioo_mem_nhds hl hr] with y hy
      rw [hq y, hp y ⟨hy.1.le, hy.2.le⟩]
    have hfin := (hd.congr_of_eventuallyEq hLoc).deriv
    linarith only [hfin]
  · rw [ite_eq_right hgap]
    have hcontact : C x = H x := by
      have hn := (twoFootEnvelope_gap_bound hh hLip x).1
      exact (sub_nonneg.mp hn).antisymm (sub_nonpos.mp (le_of_not_gt hgap))
    rw [hq, (twoFootEnvelope_contact_hasDerivAt hh hLip hcontact (hU x)).deriv] at hx
    exact hx (sub_self _)

/-- The spatial partition formula for the actual W34 height gap at any positive time. -/
theorem physicalKSHeightGap_second_deriv_ae_space (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    let H := physicalKSHeight φ₀ hφ t
    let U := physicalKSHeightSlope φ₀ hφ t
    let Δ := fun x => H x - twoFootEnvelope H h x
    ∀ᵐ x : ℝ, deriv (deriv Δ) x = (if 0 < Δ x then deriv U x + 1 / h else 0) := by
  obtain ⟨L, _, hL⟩ := physicalKSHeight_space_lipschitz_on φ₀ hφ ht (le_refl t)
  obtain ⟨K, hK⟩ := physicalKSHeightSlope_lipschitz φ₀ hφ ht
  have hDU : Differentiable ℝ (physicalKSHeightSlope φ₀ hφ t) := by
    intro x
    let F := fun y => globalHeightRepresentativeTime φ₀ hφ t y
    have hF := (globalHeightRepresentativeTime_spatial_and_timePDE φ₀ hφ t ht).1
    have hd : Differentiable ℝ (iteratedDeriv 1 F) := by
      exact hF.differentiable_iteratedDeriv 1 (by norm_num)
    exact (hasDerivAt_twiceRe (hd x).hasDerivAt).differentiableAt
  exact twoFootEnvelope_gap_second_deriv_ae hh (hL t ⟨le_rfl, le_rfl⟩)
    (fun x => (physicalKSHeight_derivative_laws φ₀ hφ ht x).1) hDU hK

end KS.Stability
