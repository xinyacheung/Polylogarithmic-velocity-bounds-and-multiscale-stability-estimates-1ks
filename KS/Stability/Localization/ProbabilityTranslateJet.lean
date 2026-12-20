import KS.Stability.Localization.HeightSmoothedTimeJet
import Mathlib.Analysis.Calculus.ParametricIntegral
open Set MeasureTheory Filter
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Derivatives of translations averaged on a compact probability
band. The local domination here need only hold for this particular
smooth integrand, not uniformly along a sequence. -/
theorem local_probability_translate_jet (π : Measure ℝ) [IsProbabilityMeasure π]
    (l h : ℝ) (supp : ∀ᵐ z ∂π,z∈Icc l h) (H U : ℝ→ℝ) (cu : Continuous U)
    (der : ∀ y,HasDerivAt H (U y) y) (c : ℝ) :
    HasDerivAt (fun m => ∫ z,H (m+z) ∂π) (∫ z,U (c+z) ∂π) c := by
  let S := Ioo (c-1) (c+1)
  have ch : Continuous H := continuous_iff_continuousAt.mpr fun x => (der x).continuousAt
  have cap (f : ℝ→ℝ) (cf : Continuous f) : ∃ K : ℝ,∀ m∈S,∀ z∈Icc l h,|f (m+z)|≤K := by
    obtain ⟨K,b⟩ := isCompact_Icc.bddAbove_image (K:=Icc (c-1+l) (c+1+h)) cf.abs.continuousOn
    exact ⟨K,fun m hm z hz => b ⟨m+z,⟨add_le_add hm.1.le hz.1,add_le_add hm.2.le hz.2⟩,rfl⟩⟩
  have hc : c∈S := ⟨by linarith,by linarith⟩
  obtain ⟨A,bh⟩ := cap H ch
  obtain ⟨K,bu⟩ := cap U cu
  let F := fun m z => H (m+z)
  let D := fun m z => U (m+z)
  have fme (m : ℝ) : AEStronglyMeasurable (F m) π := (ch.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  have fi : Integrable (F c) π := memLp_one_iff_integrable.mp (MemLp.of_bound (fme c) A (supp.mono (bh c hc)))
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=D) (bound:=fun _ => K)
    (isOpen_Ioo.mem_nhds hc) (Eventually.of_forall fme) fi
    ((cu.comp (continuous_const.add continuous_id)).aestronglyMeasurable) ?_ (integrable_const K) ?_).2
  · exact supp.mono fun z hz m hm => bu m hm z hz
  · apply Eventually.of_forall
    intro z m _
    have d := (der (m+z)).comp m ((hasDerivAt_id m).add_const z)
    simpa only [F,D,Function.comp_def,id_eq,mul_one] using d
end KS.Stability