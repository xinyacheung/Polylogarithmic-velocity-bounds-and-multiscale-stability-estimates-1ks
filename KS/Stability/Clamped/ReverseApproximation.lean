import KS.Stability.Clamped.ReverseTests
import KS.Stability.Clamped.Approximation
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology
namespace KS.Stability

def ReverseSectionSolves {T : ℝ≥0} (P : PhysicalSection T)
    (d : C(TimeInterval T, ℝ)) (hd : ∀ t, 0 < d t)
    (U : C(TimeInterval T × ℝ, ℝ)) (v e : ℝ) : Prop :=
  ∀ t : TimeInterval T, ∀ i, HasDerivAt (fun r => P.X r i)
    (∑ j, (clampedEntry d hd U v e (P.b i) (P.b j) (P.rep i).1 (P.rep j).1)
      (timeReverse T t) * P.X t.val j) t.val

/-- All fields use forward age from the physical terminal time. In particular
`initial` is the terminal datum, not a second unrelated initial datum. -/
structure ReverseApproximation {T : ℝ≥0} (d : C(TimeInterval T, ℝ))
    (hd : ∀ t, 0 < d t) (U : C(TimeInterval T × ℝ, ℝ)) (v e M : ℝ) (g : CellL2) where
  sectionPath : TestFamily → PhysicalSection T
  trace : TimeInterval T → CellL2
  ode : ∀ S, ReverseSectionSolves (sectionPath S) d hd U v e
  includes : ∀ S, ∀ x : clampedSubspace, x ∈ S →
    ∃ c : Fin (sectionPath S).n → ℝ, x.val = ∑ i, c i • (sectionPath S).z i
  energy : ∀ S, ∀ t : TimeInterval T,
    Real.exp (-(1+M)*t.val) * ‖(sectionPath S).path t.val‖^2 +
      (∫ r in (0:ℝ)..t.val, Real.exp (-(1+M)*r) *
        sectionDiss (sectionPath S) (d.comp (timeReverse T)) r) ≤ ‖g‖^2
  bound : ∀ t, ‖trace t‖ ≤ Real.sqrt (Real.exp ((1+M)*t.val) * ‖g‖^2)
  weak : ∀ t x, Tendsto (fun S => inner ℝ ((sectionPath S).path t.val) x)
    testFilter (𝓝 (inner ℝ (trace t) x))
  initial : trace ⟨0, le_rfl, T.property⟩ = g
  initialStrong : Tendsto (fun S => (sectionPath S).path 0) testFilter (𝓝 g)

theorem reverse_approximation_exists {T : ℝ≥0}
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (hs : 0 < s) (l d : C(TimeInterval T, ℝ)) (hd : ∀ t, 0 < d t)
    (v e M : ℝ) (hM : ∀ t : TimeInterval T, ∀ y ∈ Icc (0:ℝ) 1,
      deriv (physicalKSHeightSlope φ hφ (s+t.val)) (l t+d t*y) ≤ M)
    (g : CellL2) :
    Nonempty (ReverseApproximation d hd (pulledPhysicalSlope φ hφ s hs l d) v e M g) := by
  classical
  let V := fun S : TestFamily => S.image (fun x => x.val)
  have hV (S) : ∀ x ∈ V S, x ∈ clampedSubspace := by
    intro x hx
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx
    exact w.property
  choose P hspan hinit hODE henergy using fun S =>
    reverse_finite_test_evolution φ hφ s hs l d hd v e M hM g (V S) (hV S)
  have hE (S : TestFamily) (t : TimeInterval T) :
      Real.exp (-(1+M)*t.val) * ‖(P S).path t.val‖^2 +
        (∫ r in (0:ℝ)..t.val, Real.exp (-(1+M)*r) *
          sectionDiss (P S) (d.comp (timeReverse T)) r) ≤ ‖g‖^2 := henergy S t
  have bound (t : TimeInterval T) (S : TestFamily) :
      ‖(P S).path t.val‖ ≤ Real.sqrt (Real.exp ((1+M)*t.val) * ‖g‖^2) := by
    have hp : 0 ≤ ∫ r in (0:ℝ)..t.val, Real.exp (-(1+M)*r) *
        sectionDiss (P S) (d.comp (timeReverse T)) r :=
      intervalIntegral.integral_nonneg t.property.1 (fun r _ => mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (by positivity)
          (intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _))))
    have H := (le_add_of_nonneg_right hp).trans (hE S t)
    apply Real.le_sqrt_of_sq_le
    have HH := mul_le_mul_of_nonneg_left H (Real.exp_pos ((1+M)*t.val)).le
    simpa only [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel,
      Real.exp_zero, one_mul] using HH
  choose W hW hw using fun (t : TimeInterval T) => hilbert_weak_limit testFilter
    (fun S => (P S).path t.val) _ (Real.sqrt_nonneg _) (bound t)
  let t₀ : TimeInterval T := ⟨0, le_rfl, T.property⟩
  have initial : W t₀ = g := by
    apply clamped_tests_separate
    intro x
    have he : ∀ᶠ S : TestFamily in (testFilter : Filter TestFamily),
        inner ℝ ((P S).path t₀.val) x.val = inner ℝ g x.val := by
      apply (Ultrafilter.of_le (atTop : Filter TestFamily))
      filter_upwards [eventually_ge_atTop ({x} : TestFamily)] with S hS
      exact hinit S x.val (Finset.mem_image_of_mem _ (hS (Finset.mem_singleton_self x)))
    exact tendsto_nhds_unique (hw t₀ x.val)
      (tendsto_const_nhds.congr' (he.mono fun _ h => h.symm))
  refine ⟨⟨P, W, hODE, fun S x hx =>
    hspan S x.val (Finset.mem_image_of_mem _ hx), hE, hW, hw, initial, ?_⟩⟩
  have hb (S : TestFamily) : ‖(P S).path 0‖^2 ≤ ‖g‖^2 := by
    simpa [t₀] using hE S t₀
  have hc := hw t₀ g
  rw [initial, real_inner_self_eq_norm_sq] at hc
  change Tendsto (fun S => inner ℝ ((P S).path 0) g) testFilter _ at hc
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hz : ‖g‖^2 - ε^2/2 < ‖g‖^2 := by nlinarith [sq_pos_of_pos hε]
  filter_upwards [hc.eventually (Ioi_mem_nhds hz)] with S hS
  rw [dist_eq_norm]
  have hi := norm_sub_sq_real ((P S).path 0) g
  change ‖g‖^2 - ε^2/2 < inner ℝ ((P S).path 0) g at hS
  nlinarith [hb S, norm_nonneg ((P S).path 0-g)]

end KS.Stability
