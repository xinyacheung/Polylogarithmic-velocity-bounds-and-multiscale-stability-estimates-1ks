import KS.Stability.Localization.GibbsSpaceJet
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- The hierarchy for the Gibbs exponential is supplied by the actual
translated physical velocity through its third spatial derivative. -/
theorem local_gibbs_actual_smoothed_jet (φ : H1) (realφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p epoch x₀ r L a b : ℝ) (ab : a≤b) (lp : 0<L) (pos : ∀ t∈Icc a b,0<epoch+r^4*(L*t))
    (k : ℝ→ℝ) (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (sp : 0<s) (ss : 2*s<1/2)
    (ck : Continuous k) (supp : Function.support k⊆Ioo s (2*s)) (ps : ∀ᵐ h ∂π,h∈Ioo s (2*s))
    (density : ∀ f : ℝ→ℝ,(∫ h,f h ∂π)=∫ h,k h*f h) :
    let U := finiteProtectedHLSlowVelocity φ realφ p epoch x₀ r L
    let H := finiteProtectedHLSlowHeight φ realφ p epoch x₀ r L
    let S := fun t x => ∫ h,H t (x+h) ∂π
    let Sx := fun t x => ∫ h,U t (x+h) ∂π
    GibbsSpaceJet (Icc a b) (Icc (-(1/2):ℝ) (1/2)) 4 S ∧
    ∀ t∈Icc a b,∀ x,HasDerivAt (S t) (Sx t x) x := by
  intro U H S Sx
  obtain ⟨Cg,Ds,Dg⟩ := local_physical_smooth_space_slots φ realφ p epoch x₀ r L a b ab lp pos k π s sp ss ck supp ps density
  have C := local_physical_smooth_height_continuity φ realφ p epoch x₀ r L a b ab pos k π s sp ss ck supp density
  have G := GibbsSpaceJet.of_slots (n:=3) _ Cg Dg
  refine ⟨⟨C,_,Ds,G⟩,?_⟩
  simpa only [iteratedDeriv_zero] using Ds
end KS.Stability
