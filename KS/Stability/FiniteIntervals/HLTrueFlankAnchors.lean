import KS.Stability.Reverse.JointTruePlateauSample
open Set MeasureTheory SchwartzMap
namespace KS.Stability
private theorem actual_flank_value (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {t r x l u : ℝ} (ht : 0<t) (hr : r≠0) (lu : l≤u)
    (support : ∀ y,r⁻¹*(x-y)∈Icc (1:ℝ) 2 → y∈Icc l u) :
    ∃ y∈Icc l u,physicalKSHeightSlope φ hφ t y=
      physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel (physicalFlankKernel r hr) x) t := by
  let U:=physicalKSHeightSlope φ hφ t
  have co : Continuous U:=(physicalKSHeightSlope_space_contDiff_four φ hφ ht).continuous
  obtain ⟨a,ma,mn⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr lu) co.continuousOn
  obtain ⟨b,mb,mx⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr lu) co.continuousOn
  let S:=physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel (physicalFlankKernel r hr) x) t
  have bound : |S-(U a+U b)/2|≤(U b-U a)/2:=by
    apply reverse_joint_true_plateau_sample φ hφ r hr ht
    intro y hy
    change |U y-(U a+U b)/2|≤_
    have A : U a≤U y:=mn (support y hy)
    have B : U y≤U b:=mx (support y hy)
    exact abs_le.mpr ⟨by linarith only [A],by linarith only [B]⟩
  apply isPreconnected_Icc.intermediate_value ma mb co.continuousOn
  exact ⟨by linarith only [(abs_le.mp bound).1], by linarith only [(abs_le.mp bound).2]⟩
/-- Each actual positive flank average is attained by the physical velocity
on its own sample interval. The raw measured midpoint and jump thus have
two exact anchors before any least-squares phase is selected. -/
theorem finite_HL_true_flank_anchors (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {t r : ℝ} (ht : 0<t) (rp : 0<r) (z : ℝ) :
    let m:=physicalTwoFlankCenter φ hφ r rp t z
    let a:=physicalTwoFlankHalfJump φ hφ r rp t z
    ∃ x∈Icc (z-2*r) (z-r),∃ y∈Icc (z+r) (z+2*r),
        physicalKSHeightSlope φ hφ t x=m+a ∧ physicalKSHeightSlope φ hφ t y=m-a := by
  intro m a
  obtain ⟨x,hx,L⟩:=actual_flank_value φ hφ (x:=z) ht rp.ne' (show z-2*r≤z-r by linarith) (by
    intro y h
    obtain ⟨h1,h2⟩:=h
    rw [←div_eq_inv_mul] at h1 h2
    exact ⟨by linarith only [(div_le_iff₀ rp).mp h2],by linarith only [(le_div_iff₀ rp).mp h1]⟩)
  obtain ⟨y,hy,R⟩:=actual_flank_value φ hφ (x:=z) ht (neg_ne_zero.mpr rp.ne') (show z+r≤z+2*r by linarith) (by
    intro y h
    obtain ⟨h1,h2⟩:=h
    rw [←div_eq_inv_mul] at h1 h2
    exact ⟨by linarith only [(le_div_iff_of_neg (neg_lt_zero.mpr rp)).mp h1],by linarith only [(div_le_iff_of_neg (neg_lt_zero.mpr rp)).mp h2]⟩)
  refine ⟨x,hx,y,hy,?_,?_⟩ <;> dsimp only [m,a,physicalTwoFlankCenter,physicalTwoFlankHalfJump] <;> linarith only [L,R]
end KS.Stability