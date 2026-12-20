import KS.Stability.Reverse.JointLocalMarkerSticking
open Set MeasureTheory
namespace KS.Stability

/-- The actual finite parent-grid trajectories preserve their initial
order on every protected subwindow. A first reversal would force a true
meeting, where the already verified sticking theorem applies. -/
theorem actual_deep_wing_physical_marker_order (H : ℝ → ℝ → ℝ)
    {a b h T s t : ℝ} (hp : 0<h) (s0 : 0≤s) (st : s≤t) (tT : t≤T)
    (hc : ∀ τ∈Icc 0 T,ContinuousOn (H τ) (Icc a b))
    (X Y : ℝ → ℝ)
    (xa : AbsolutelyContinuousOnInterval X 0 T) (ya : AbsolutelyContinuousOnInterval Y 0 T)
    (xv : actualFiniteMarkerVelocity H a b h T X)
    (yv : actualFiniteMarkerVelocity H a b h T Y)
    (init : X s≤Y s) : X t≤Y t := by
  by_contra! contra
  let D := fun τ => X τ-Y τ
  have B : Icc s t⊆Icc 0 T := Icc_subset_Icc s0 tT
  have A : ContinuousOn D (Icc s t) := by
    have H := (xa.sub ya).continuousOn
    rw [uIcc_of_le (s0.trans (st.trans tT))] at H
    exact H.mono B
  obtain ⟨z,hz,eq⟩ := intermediate_value_Icc st A
    (show (0:ℝ)∈Icc (D s) (D t) from ⟨sub_nonpos.mpr init,sub_nonneg.mpr contra.le⟩)
  have E : Y z=X z := (sub_eq_zero.mp eq).symm
  have stick := (reverse_joint_local_marker_sticking H X Y hp (s0.trans hz.1) hz.2 tT hc xa ya xv yv).2
  exact contra.ne (stick E)

end KS.Stability
