import KS.Stability.Localization.PhysicalPotentialTimeFaces
import KS.Stability.Localization.InteractionBoxExtension
open Set MeasureTheory SchwartzMap Filter
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- The time derivative of an actual spatially smoothed height at an
interior time. All spatial derivatives of the dispersive residual have
been transferred to the fixed kernel. -/
theorem local_height_smoothed_time_jet (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p epoch x₀ r L a b : ℝ) (lp : 0<L) (ab : a≤b) (pos : ∀ t∈Icc a b,0<epoch+r^4*(L*t))
    (k : ℕ → ℝ → ℝ) (ck : ∀ i≤3,Continuous (k i))
    (dk : ∀ i<3,∀ y∈Icc (-1:ℝ) 1,HasDerivAt (k i) (k (i+1) y) y)
    (wall : ∀ i<3,k i (-1)=0 ∧ k i 1=0) :
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    let H := finiteProtectedHLSlowHeight φ hφ p epoch x₀ r L
    let G := fun t y => -k 0 y*(U t y)^2/2+((L^3)⁻¹*k 3 y+(r^2/L)*k 1 y)*U t y
    ∀ t∈Ioo a b,HasDerivAt (fun s => ∫ y in (-1:ℝ)..1,k 0 y*H s y)
      (∫ y in (-1:ℝ)..1,G t y) t := by
  intro U H G t ht
  let S := fun s => ∫ y in (-1:ℝ)..1,k 0 y*H s y
  let box := Icc a b ×ˢ Icc (-1:ℝ) 1
  have C : ContinuousOn (fun z : ℝ×ℝ => U z.1 z.2) box := by
    simpa only [Function.uncurry_def,iteratedDeriv_zero] using finite_HL_joint_slow_jet φ hφ (p:=p) (x₀:=x₀) (l:=(-1:ℝ)) (h:=1) pos 0 (by decide)
  have cut (i : ℕ) (hi : i≤3) : ContinuousOn (fun z : ℝ×ℝ => k i z.2) box := ((ck i hi).comp continuous_snd).continuousOn
  have cg : ContinuousOn (Function.uncurry G) box := (((cut 0 (by decide)).neg.mul (C.pow 2)).div_const 2).add
    (((continuousOn_const.mul (cut 3 (by decide))).add (continuousOn_const.mul (cut 1 (by decide)))).mul C)
  obtain ⟨V,cv,_,agree⟩ := local_interaction_box_extension G ab (by norm_num) cg
  let D := fun s => ∫ y in (-1:ℝ)..1,V s y
  have cd : Continuous D := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) cv _ _
  have eq (s : ℝ) (hs : s∈Icc a b) : D s=∫ y in (-1:ℝ)..1,G s y :=
    intervalIntegral.integral_congr (fun y hy => agree s hs y (by rwa [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] at hy))
  have der := (intervalIntegral.integral_hasDerivAt_right (cd.intervalIntegrable (μ:=volume) a t)
    (cd.stronglyMeasurableAtFilter volume _) cd.continuousAt).add_const (S a)
  rw [←eq t (mem_Icc_of_Ioo ht)]
  apply der.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  have js := mem_Icc_of_Ioo hs
  have A := local_physical_potential_time_faces φ hφ p epoch x₀ r L a s lp js.1
    (fun z hz => pos z ⟨hz.1,hz.2.trans js.2⟩) k ck dk wall
  have I (u : ℝ) (hu : u∈Icc a b) : IntervalIntegrable (fun y => k 0 y*H u y) volume (-1) 1 :=
    ((ck 0 (by decide)).mul (continuous_iff_continuousAt.mpr fun y =>
      (hasDerivAt_finiteProtectedHLSlowHeight_space φ hφ (p:=p) (x₀:=x₀) lp (pos u hu) y).continuousAt)).intervalIntegrable _ _
  change (∫ y in (-1:ℝ)..1,k 0 y*H s y-k 0 y*H a y)=∫ u in a..s,∫ y in (-1:ℝ)..1,G u y at A
  rw [intervalIntegral.integral_sub (I s js) (I a ⟨le_rfl,ab⟩)] at A
  change S s-S a=∫ u in a..s,∫ y in (-1:ℝ)..1,G u y at A
  have B : (∫ u in a..s,D u)=∫ u in a..s,∫ y in (-1:ℝ)..1,G u y :=
    intervalIntegral.integral_congr (fun u hu => eq u (by rw [uIcc_of_le js.1] at hu; exact ⟨hu.1,hu.2.trans js.2⟩))
  change S s=(∫ u in a..s,D u)+S a
  linarith only [A,B]
end KS.Stability