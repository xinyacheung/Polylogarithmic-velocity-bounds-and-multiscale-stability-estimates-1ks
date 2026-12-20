import KS.Stability.DeepWings.ActualLocalPhaseSelection
import KS.Stability.DeepWings.ActualFinitePhase

open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- Select one measurable actual phase on the schedule interval, with
no assertion of full-line phase attainment when the activation is
zero. On the active set it minimizes the complete physical square. -/
theorem actual_deep_wing_measurable_active_physical_phase (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) {a b c d W : ℝ} (ap : 0<a)
    (ab : a≤b) (_cd : c≤d) (Wp : 0≤W) (m k z gate : ℝ→ℝ) (Φ : ℝ→ℝ)
    (ψ : ℝ→ℝ→ℝ)
    (mc : ContinuousOn m (Icc a b)) (kc : ContinuousOn k (Icc a b))
    (zc : ContinuousOn z (Icc a b)) (Φc : Continuous Φ)
    (ψc : ContinuousOn (Function.uncurry ψ) (Icc a b ×ˢ (univ : Set ℝ)))
    (ψoff : ∀ t∈Icc a b,∀ x∉Icc c d,ψ t x=0) :
    let U := physicalKSHeightSlope φ hφ
    let F := fun t y=>∫ x,(ψ t x)^2*(U t x-(m t+(k t)^3*Φ (k t*(x-y))))^2
    (∀ t∈Icc a b,0<gate t → ∃ q, |q-z t|≤W ∧ ∀ y,F t q≤F t y) →
    ∃ ξ : ℝ→ℝ, Measurable ξ ∧
      ∀ t∈Icc a b,0<gate t → ∀ y,F t (ξ t)≤F t y := by
  intro U F localMin
  obtain ⟨Z,hZ⟩ := isCompact_Icc.exists_bound_of_continuousOn zc
  let L := max (0:ℝ) Z
  let R := L+W
  have LR : -R≤R := by dsimp only [R,L]; linarith only [Wp,le_max_left (0:ℝ) Z]
  let times := Icc a b ×ˢ Icc (-R) R
  let input := fun w : (ℝ×ℝ)×ℝ => (w.1.1,w.2)
  have inputC : Continuous input := continuous_fst.fst.prodMk continuous_snd
  have Map : MapsTo input (times ×ˢ (univ : Set ℝ)) (Icc a b ×ˢ (univ : Set ℝ)) :=
    fun w hw=>⟨hw.1.1,mem_univ _⟩
  have Uc0 := physicalKS_slope_joint_jet φ hφ 0 (by decide)
  have Uc : ContinuousOn (Function.uncurry U) (Icc a b ×ˢ (univ : Set ℝ)) := by
    refine (show ContinuousOn (Function.uncurry U) (Ioi (0:ℝ) ×ˢ (univ : Set ℝ)) from ?_).mono ?_
    · simpa only [U,Function.uncurry_def,iteratedDeriv_zero] using Uc0
    · exact fun w hw=>⟨ap.trans_le hw.1.1,mem_univ _⟩
  have Jm := mc.comp (continuous_fst.fst.continuousOn)
    (show MapsTo (fun w : (ℝ×ℝ)×ℝ=>w.1.1) (times ×ˢ (univ : Set ℝ)) (Icc a b) from fun w hw=>hw.1.1)
  have Jk := kc.comp (continuous_fst.fst.continuousOn)
    (show MapsTo (fun w : (ℝ×ℝ)×ℝ=>w.1.1) (times ×ˢ (univ : Set ℝ)) (Icc a b) from fun w hw=>hw.1.1)
  let f := fun (w : ℝ×ℝ) x => (ψ w.1 x)^2*(U w.1 x-
    (m w.1+(k w.1)^3*Φ (k w.1*(x-w.2))))^2
  have body : ContinuousOn (Function.uncurry f) (times ×ˢ (univ : Set ℝ)) :=
    ((ψc.comp inputC.continuousOn Map).pow 2).mul
      (((Uc.comp inputC.continuousOn Map).sub (Jm.add ((Jk.pow 3).mul
        (Φc.comp_continuousOn (Jk.mul ((continuous_snd.sub continuous_fst.snd).continuousOn)))))).pow 2)
  have Fcont : ContinuousOn (Function.uncurry F) times := by
    apply continuousOn_integral_of_compact_support (f:=f) (μ:=volume) (isCompact_Icc : IsCompact (Icc c d)) body
    intro w x hw hx
    simp only [f,ψoff w.1 hw.1 x hx,zero_pow (by decide : (2:ℕ)≠0),zero_mul]
  obtain ⟨ξ,ξM,select⟩ := actual_deep_wing_measurable_least_phase_on_rect F ab LR Fcont
  refine ⟨ξ,ξM,fun t ht gt y=>?_⟩
  obtain ⟨q,hq,minq⟩ := localMin t ht gt
  have bound : |q|≤R := by
    have H := abs_add_le (q-z t) (z t)
    rw [sub_add_cancel] at H
    exact H.trans (by dsimp only [R,L]; linarith only [hq,(show |z t|≤Z from by simpa only [Real.norm_eq_abs] using hZ t ht),le_max_right (0:ℝ) Z])
  exact ((select t ht).2.1 q (abs_le.mp bound)).trans (minq y)

end KS.Stability
