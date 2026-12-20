import KS.Stability.Clamped.WeakSections
import KS.Stability.Clamped.TestsSeparate
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology
namespace KS.Stability

structure ClampedApproximation {T : ℝ≥0} (d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t)
    (U : C(TimeInterval T × ℝ,ℝ)) (v e M : ℝ) (f : CellL2) where
  sectionPath : TestFamily → PhysicalSection T
  trace : TimeInterval T → CellL2
  ode : ∀ S,SectionSolves (sectionPath S) d hd U v e
  includes : ∀ S,∀ x : clampedSubspace,x ∈ S → ∃ c : Fin (sectionPath S).n → ℝ,
    x.val=∑ i,c i • (sectionPath S).z i
  energy : ∀ S,∀ t : TimeInterval T, Real.exp (-(1+M)*t.val)*‖(sectionPath S).path t.val‖^2 +
    (∫ r in (0:ℝ)..t.val,Real.exp (-(1+M)*r)*sectionDiss (sectionPath S) d r) ≤ ‖f‖^2
  bound : ∀ t,‖trace t‖ ≤ Real.sqrt (Real.exp ((1+M)*t.val)*‖f‖^2)
  weak : ∀ t x,Tendsto (fun S => inner ℝ ((sectionPath S).path t.val) x)
    testFilter (𝓝 (inner ℝ (trace t) x))
  initial : trace ⟨0,le_rfl,T.property⟩=f
  initialStrong : Tendsto (fun S => (sectionPath S).path 0) testFilter (𝓝 f)

theorem clamped_approximation_exists {T : ℝ≥0} (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (hs : 0 < s) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0 < d t)
    (v e M : ℝ) (hM : ∀ t : TimeInterval T,∀ y ∈ Icc (0:ℝ) 1,
      deriv (physicalKSHeightSlope φ hφ (s+t.val)) (l t+d t*y) ≤ M) (f : CellL2) :
    Nonempty (ClampedApproximation d hd (pulledPhysicalSlope φ hφ s hs l d) v e M f) := by
  obtain ⟨P,W,hO,hS,hE,hB,hw,hi⟩ := clamped_weak_time_sections φ hφ s hs l d hd v e M hM f
  let t₀ : TimeInterval T := ⟨0,le_rfl,T.property⟩
  have he : W t₀=f := clamped_tests_separate _ _ hi
  refine ⟨⟨P,W,hO,hS,hE,hB,hw,he,?_⟩⟩
  have hb (S : TestFamily) : ‖(P S).path 0‖^2 ≤ ‖f‖^2 := by simpa [t₀] using hE S t₀
  have hc := hw t₀ f
  rw [he,real_inner_self_eq_norm_sq] at hc
  change Tendsto (fun S => inner ℝ ((P S).path 0) f) testFilter _ at hc
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hz : ‖f‖^2-ε^2/2<‖f‖^2 := by nlinarith [sq_pos_of_pos hε]
  filter_upwards [hc.eventually (Ioi_mem_nhds hz)] with S hS
  rw [dist_eq_norm]
  have hi := norm_sub_sq_real ((P S).path 0) f
  change ‖f‖^2-ε^2/2 < inner ℝ ((P S).path 0) f at hS
  nlinarith [hb S,norm_nonneg ((P S).path 0-f)]

end KS.Stability