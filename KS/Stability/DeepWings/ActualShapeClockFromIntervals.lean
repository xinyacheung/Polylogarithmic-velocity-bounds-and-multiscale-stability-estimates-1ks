import KS.Stability.DeepWings.ActualShapeClock
open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal BigOperators
namespace KS.Stability

/-- Curvature accumulated on the actual isolation intervals is the
same curvature used in the physical bad-time clock. Each interval lies
inside the one macro-window; no normalization or time-origin reset
changes the test. -/
theorem actual_deep_wing_shape_clock_from_intervals {ι : Type*} (I : Finset ι)
    (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (a b M κ amp C : ℝ) (ab : a≤b) (M1 : 1≤M) (ap : 0<amp)
    (s f l r : ι → ℝ) (ψ S : ι → ℝ → ℝ → ℝ) (A : ι → ℝ → ℝ)
    (active : ι → Set ℝ) (activeMeas : ∀ i∈I,MeasurableSet (active i))
    (window : ∀ i∈I,a≤s i ∧ s i≤f i ∧ f i≤b)
    (spatial : ∀ i∈I,l i≤r i) (ma : ∀ i∈I,Measurable (A i)) :
    let U := physicalKSHeightSlope φ hφ
    let μ := (volume : Measure ℝ).restrict (Ioc a b)
    let costs := fun i t => ∫ x in l i..r i,
      (deriv (deriv (fun y => ψ i t y*(U t y-S i t y))) x)^2
    let bad := {t : ℝ | ∃ i∈I,t∈Ioc (s i) (f i) ∧ t∈active i ∧ (A i t)^3*M^(-30*κ)≤costs i t}
    (∀ i∈I,Measurable (costs i)) →
    (∀ i∈I,IntervalIntegrable (costs i) volume (s i) (f i)) →
    (∀ i∈I,∀ t∈Ioc (s i) (f i),t∈active i → amp*M^(1-κ)≤A i t) →
    (∑ i∈I,∫ t in s i..f i,costs i t)≤C*(b-a)*M^(3-60*κ) →
    MeasurableSet bad ∧ μ.real bad≤(C/amp^3)*(b-a)*M^(-27*κ) := by
  intro U μ costs bad hc hi lower total
  let price := fun i => (Ioc (s i) (f i)).indicator (costs i)
  have incl (i : ι) (hI : i∈I) : Ioc (s i) (f i)⊆Ioc a b :=
    Ioc_subset_Ioc (window i hI).1 (window i hI).2.2
  have restrict (i : ι) (hI : i∈I) : μ.restrict (Ioc (s i) (f i))=
      volume.restrict (Ioc (s i) (f i)) := by
    dsimp only [μ]
    rw [Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr (incl i hI)]
  have paid (i : ι) (hI : i∈I) : (∫ t,price i t ∂μ)=∫ t in s i..f i,costs i t := by
    simp only [price,integral_indicator measurableSet_Ioc,intervalIntegral.integral_of_le (window i hI).2.1,restrict i hI]
  have hi' (i : ι) (hI : i∈I) : Integrable (price i) μ := by
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    change Integrable (costs i) (μ.restrict (Ioc (s i) (f i)))
    rw [restrict i hI]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (window i hI).2.1).mp (hi i hI)
  apply actual_deep_wing_shape_clock I φ hφ a b M κ amp C ab M1 ap
    s f l r ψ S A active activeMeas spatial ma hc hi' lower
  exact (Finset.sum_congr rfl paid).trans_le total

end KS.Stability
