import KS.Stability.Estimates.PositiveMildThirdDerivativeLift
import KS.Regularity.HeightClassical

open Set Filter MeasureTheory SchwartzMap LineDeriv
open scoped BoundedContinuousFunction NNReal ContDiff Topology

namespace KS.Stability

/-- The extra weak derivative of the positive-time slope gives a
jointly continuous fifth spatial height derivative for the same W34
solution. The trajectory used to identify it is the actual slope. -/
theorem continuousOn_globalHeight_fifthSpatialDerivative (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) :
    ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv 5
      (fun x => globalHeightRepresentativeTime φ hφ p.1 x) p.2)
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) ∧
    ∀ t : ℝ, 0 < t → Differentiable ℝ
      (iteratedDeriv 4 (fun x => globalHeightRepresentativeTime φ hφ t x)) := by
  have H (t : ℝ) (ht : 0 < t) :
      ∃ V₁ : ℝ × ℝ → ℂ, Continuous V₁ ∧
        Differentiable ℝ (iteratedDeriv 4 (fun x => globalHeightRepresentativeTime φ hφ t x)) ∧
        (∀ y : ℝ, ∀ᶠ p : ℝ × ℝ in 𝓝 (t,y),
          iteratedDeriv 5 (fun x => globalHeightRepresentativeTime φ hφ p.1 x) p.2 = V₁ p) := by
    let b : ℝ≥0 := ⟨t/2,(half_pos ht).le⟩
    let T : ℝ≥0 := ⟨t+1,by positivity⟩
    have hb : 0 < b := half_pos ht
    have htI : t ∈ Ioo (b : ℝ) (T : ℝ) := ⟨half_lt_self ht,lt_add_one _⟩
    have hbT : b ≤ T := (htI.1.trans htI.2).le
    let Φ := globalHeightRestriction T (globalHeight φ hφ)
    let u := heightSlopeTrajectory T Φ
    let V := mildD2H2Trajectory 0 b T hb hbT (h1D1 φ) u
    have hWP := globalHeight_schwartzIntegral φ hφ T
    have hu := heightSlope_mild_of_schwartzIntegral T φ Φ hWP
    obtain ⟨Z,hZ⟩ := exists_mildD3H2Trajectory 0 b T hb hbT (h1D1 φ) u hu
    have hEq (s : Icc (b : ℝ) (T : ℝ)) :
        (h2Representative0 (Z s) : ℝ → ℂ) = h2Representative1 (V s) := by
      have hp := h2Representative0_ae (Z s)
      rw [hZ s] at hp
      exact Measure.eq_of_ae_eq (hp.trans (h2Representative1_ae (V s)).symm)
        (h2Representative0 (Z s)).continuous (h2Representative1 (V s)).continuous
    have hasD (r : ℝ) (hr : r ∈ Ioo (b : ℝ) (T : ℝ)) (x : ℝ) :
        HasDerivAt (iteratedDeriv 4 (fun y => globalHeightRepresentativeTime φ hφ r y))
          (h2Representative1 (Z ⟨r,⟨hr.1.le,hr.2.le⟩⟩) x) x := by
      let s : Icc (b : ℝ) (T : ℝ) := ⟨r,⟨hr.1.le,hr.2.le⟩⟩
      have hs : (fun y => globalHeightRepresentativeTime φ hφ r y) =
          (h1Representative (Φ (includeTimeIntervalFrom b T s)) : ℝ → ℂ) :=
        congrArg (fun f : ℝ →ᵇ ℂ => (f : ℝ → ℂ))
          (globalHeightRepresentativeTime_restriction_apply φ hφ T (includeTimeIntervalFrom b T s))
      have h4 :
          iteratedDeriv 4 (fun y => globalHeightRepresentativeTime φ hφ r y) =
            (h2Representative1 (V s) : ℝ → ℂ) := by
        rw [hs]
        exact funext fun y => (heightRepresentative_spatialDerivatives_on_tail b T hb hbT φ Φ hWP s).2 y |>.2.2.2
      rw [h4,← hEq s]
      exact hasDerivAt_h2Representative0 (Z s) x
    have hbTR : (b : ℝ) ≤ (T : ℝ) := hbT
    let g : ℝ × ℝ → ℂ := fun p => h2Representative1
      (Z (projIcc (b : ℝ) (T : ℝ) hbTR p.1)) p.2
    have hcont : Continuous g :=
      (h2Representative1.continuous.comp (Z.continuous.comp
        (continuous_projIcc.comp continuous_fst))).eval continuous_snd
    have hNear (y : ℝ) : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,y),
        iteratedDeriv 5 (fun x => globalHeightRepresentativeTime φ hφ p.1 x) p.2 = g p := by
      filter_upwards [continuous_fst.continuousAt.tendsto.eventually (Ioo_mem_nhds htI.1 htI.2)] with p hp
      dsimp [g]
      rw [projIcc_of_mem hbTR (show p.1 ∈ Icc (b : ℝ) (T : ℝ) from ⟨hp.1.le,hp.2.le⟩)]
      change iteratedDeriv (4+1) _ _ = _
      rw [iteratedDeriv_succ]
      exact (hasD p.1 hp p.2).deriv
    exact ⟨g,hcont,fun y => (hasD t htI y).differentiableAt,hNear⟩
  refine ⟨?_,fun t ht => ?_⟩
  · intro p hp
    obtain ⟨g,hg,_,he⟩ := H p.1 hp.1
    exact (hg.continuousAt.congr_of_eventuallyEq (he p.2)).continuousWithinAt
  · exact (H t ht).choose_spec.2.1


end KS.Stability
