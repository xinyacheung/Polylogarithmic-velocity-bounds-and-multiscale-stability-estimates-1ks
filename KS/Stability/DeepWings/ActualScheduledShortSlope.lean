import KS.Stability.Flanks.ReceiverWindowWings
import KS.Stability.DeepWings.ActualMacroFootToSlope

open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- Convert the already-audited scheduled wing source to the slopes of
the actual layer with age h. The parent record supplies only the frame
and walls to the short source, never its longer envelope. -/
theorem actual_deep_wing_scheduled_short_slope {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) {t z h V rad : ℝ} (tp : 0<t)
    (hp : 0<h) (vp : 0<V)
    (cap : ∀ x∈Icc j.u j.v,|physicalKSGalileanVelocity φ hφ j.speed j.epoch t x|≤V)
    (audited : MacroFlankRealWingOscillation j t z V h rad) :
    let H := physicalKSGalileanHeight φ hφ j.speed j.epoch t
    let F := twoFootEnvelopeIn H h j.u j.v
    ∀ q∈({(z+2*h*V,z+(5/2)*rad),(z-(5/2)*rad,z-2*h*V)} : Set (ℝ×ℝ)),
      Icc q.1 q.2⊆Ioo (j.u+4*h*V) (j.v-4*h*V) →
      ∀ x∈Icc q.1 q.2,∀ y∈Icc q.1 q.2,|deriv F x-deriv F y|≤2*V^(1-1/24000:ℝ) := by
  intro H F q hq room
  have space (x : ℝ) (hx : x∈Icc j.u j.v) (y : ℝ) (hy : y∈Icc j.u j.v) :
      |H x-H y|≤V*|x-y| := by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (hasDerivAt_physicalKSGalileanHeight_space φ hφ j.speed j.epoch t z tp).hasDerivWithinAt)
      (fun z hz => by simpa only [Real.norm_eq_abs] using cap z hz) (convex_Icc j.u j.v) hy hx
  obtain ⟨K,kp⟩ := physicalKSHeightSlope_lipschitz φ hφ tp
  let shift := j.speed*(t-j.epoch)
  have ul (x : ℝ) (_ : x∈Ioo j.u j.v) (y : ℝ) (_ : y∈Ioo j.u j.v) :
      |physicalKSGalileanVelocity φ hφ j.speed j.epoch t x-
        physicalKSGalileanVelocity φ hφ j.speed j.epoch t y|≤(K:ℝ)*|x-y| := by
    have B := kp.dist_le_mul (x+shift) (y+shift)
    simp only [Real.dist_eq,add_sub_add_right_eq_sub] at B
    change |physicalKSHeightSlope φ hφ t (x+shift)-j.speed-
      (physicalKSHeightSlope φ hφ t (y+shift)-j.speed)|≤_
    rw [sub_sub_sub_cancel_right]
    exact B
  exact actual_deep_wing_finite_slope_oscillation_of_lab_feet φ hφ tp j.huv hp vp room space ul (audited q hq)

end KS.Stability
