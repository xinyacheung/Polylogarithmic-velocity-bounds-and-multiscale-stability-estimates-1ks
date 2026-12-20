import KS.Stability.Localization.HalfReceiverMap
open Set MeasureTheory SchwartzMap Filter
open scoped ENNReal NNReal Topology
namespace KS.Stability
theorem local_half_receiver_transfer (a b l h : ℝ) :
    let f := Prod.map (fun x : ℝ => (1/2:ℝ)*x) (fun x : ℝ => (1/2:ℝ)*x)
    let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc l h))
    let σ := (volume.restrict (Ioc (2*a) (2*b))).prod (volume.restrict (Ioc (2*l) (2*h)))
    ∀ g : ℝ × ℝ → ℝ,Integrable g μ → Integrable (g ∘ f) σ ∧ (∫ z,g (f z) ∂σ)=4*(∫ z,g z ∂μ) := by
  intro f μ σ g ig
  have eq := local_half_receiver_map a b l h
  change Measure.map f σ=(4:ℝ≥0∞) • μ at eq
  have fm : Measurable f := (measurable_const_mul _).prodMap (measurable_const_mul _)
  have gi : Integrable g (Measure.map f σ) := by rw [eq]; exact ig.smul_measure (by norm_num)
  refine ⟨gi.comp_aemeasurable fm.aemeasurable,?_⟩
  rw [←integral_map fm.aemeasurable gi.aestronglyMeasurable,eq,integral_smul_measure]
  norm_num
/-- Both bulk coordinates scale by exactly one half without changing
the velocity amplitude. The height adjusts by a factor of two. -/
theorem local_half_receiver_physical (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p epoch x₀ r L t x : ℝ) :
    finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r (L/2) t x=
      finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L ((1/2)*t) ((1/2)*x) ∧
    finiteProtectedHLSlowHeight φ hφ p epoch x₀ r (L/2) t x=
      2*finiteProtectedHLSlowHeight φ hφ p epoch x₀ r L ((1/2)*t) ((1/2)*x) := by
  have tm : L/2*t=L*((1/2)*t) := by ring
  have xx : L/2*x=L*((1/2)*x) := by ring
  constructor
  · simp only [finiteProtectedHLSlowVelocity,tm,xx]
  · simp only [finiteProtectedHLSlowHeight,tm,xx]; ring
end KS.Stability