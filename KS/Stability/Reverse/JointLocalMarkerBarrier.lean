import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.Order.IntermediateValue
open Set Filter MeasureTheory
namespace KS.Stability

/-- A signed discrepancy with nonpositive derivative on its positive set
cannot cross its initial bound. Only strictly positive elapsed times need
absolute continuity, so square-root barriers at the initial time are allowed. -/
theorem reverse_joint_local_marker_barrier (W : ℝ → ℝ) {T : ℝ}
    (tp : 0≤T) (ct : ContinuousOn W (Icc 0 T)) (init : W 0≤0)
    (ac : ∀ s, 0<s → s≤T → AbsolutelyContinuousOnInterval W s T)
    (rate : ∀ᵐ t : ℝ, t∈Icc 0 T → 0<W t → deriv W t≤0) : W T≤0 := by
  by_contra! h
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc tp ct
    (show W T/2∈Icc (W 0) (W T) from ⟨by linarith,by linarith⟩)
  have sp : 0<s := lt_of_le_of_ne hs.1 (by rintro rfl; linarith)
  let A := {x∈Icc 0 T | W x≤W T/2}
  have cl : IsClosed A := isClosed_Icc.isClosed_le ct continuousOn_const
  have K : IsCompact A := isCompact_Icc.of_isClosed_subset cl (fun _ hx => hx.1)
  have sm : s∈A := ⟨hs,eq.le⟩
  obtain ⟨u,hu,um⟩ := K.exists_isMaxOn ⟨s,sm⟩ continuous_id.continuousOn
  have sup : s≤u := um sm
  have up : 0<u := sp.trans_le sup
  have ut : u≤T := hu.1.2
  have Hu := ac u up ut
  have N : deriv W ≤ᵐ[volume.restrict (Icc u T)] (fun _ => 0) := by
    change ∀ᵐ t : ℝ ∂volume.restrict (Icc u T), deriv W t≤0
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [rate,Measure.ae_ne volume u] with t hr ht
    intro ht'
    have tu : u<t := lt_of_le_of_ne ht'.1 (Ne.symm ht)
    have tm : t ∈ Icc 0 T := ⟨up.le.trans ht'.1,ht'.2⟩
    have pos : W T/2 < W t := by
      by_contra! low
      exact (not_le_of_gt tu) (um (show t∈A from ⟨tm,low⟩))
    exact hr tm (by linarith)
  have I := intervalIntegral.integral_mono_ae_restrict ut Hu.intervalIntegrable_deriv
    (intervalIntegrable_const (μ := volume) (c := (0:ℝ))) N
  rw [Hu.integral_deriv_eq_sub] at I
  simp at I
  have low := hu.2
  change W u≤W T/2 at low
  linarith

end KS.Stability


