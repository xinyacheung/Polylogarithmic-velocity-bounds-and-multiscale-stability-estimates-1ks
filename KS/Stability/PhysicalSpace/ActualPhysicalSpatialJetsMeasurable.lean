import KS.Stability.PhysicalSpace.ActualFiniteObservedMaterial
import Mathlib.Analysis.Calculus.FDeriv.Measurable

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators

namespace KS.Stability

/-- Spatial jets are measured from the actual global height. At
nonpositive real time the existing W34 extension is the same H¹
initial trace, so it only contributes a fixed-time Borel function. -/
theorem physicalKSHeightComplexJet_measurable (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (k : ℕ) (hk : k ≤ 4) :
    Measurable (fun z : ℝ × ℝ =>
      iteratedDeriv k (fun x => globalHeightRepresentativeTime φ hφ z.1 x) z.2) := by
  classical
  let S := Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)
  let F := fun z : ℝ × ℝ =>
    iteratedDeriv k (fun x => globalHeightRepresentativeTime φ hφ z.1 x) z.2
  let G := fun z : ℝ × ℝ =>
    iteratedDeriv k (fun x => globalHeightRepresentativeTime φ hφ 0 x) z.2
  have hS : MeasurableSet S := measurableSet_Ioi.prod MeasurableSet.univ
  have hF : ContinuousOn F S :=
    continuousOn_iteratedDeriv_globalHeightRepresentativeTime_joint φ hφ k hk
  let A := S.piecewise F (fun _ => (0 : ℂ))
  have hI : Measurable A := hF.measurable_piecewise continuousOn_const hS
  have hG₀ : Measurable (iteratedDeriv k (fun x => globalHeightRepresentativeTime φ hφ 0 x)) := by
    cases k with
    | zero =>
      rw [iteratedDeriv_zero]
      exact (globalHeightRepresentativeTime φ hφ 0).continuous.measurable
    | succ k =>
      rw [iteratedDeriv_succ]
      exact measurable_deriv _
  have hG : Measurable G := hG₀.comp measurable_snd
  have hSplit : S.piecewise A G = F := by
    funext z
    by_cases hz : z ∈ S
    · rw [piecewise_eq_of_mem S A G hz]
      exact piecewise_eq_of_mem S F (fun _ => (0 : ℂ)) hz
    · have hNon : z.1 ≤ 0 := le_of_not_gt (fun h => hz ⟨h,mem_univ _⟩)
      rw [piecewise_eq_of_notMem S A G hz]
      have hTime : globalHeightRepresentativeTime φ hφ z.1 =
          globalHeightRepresentativeTime φ hφ 0 := by
        simp only [globalHeightRepresentativeTime_apply,globalHeightTimeExtend_apply,
          Real.toNNReal_of_nonpos hNon,Real.toNNReal_zero]
      change iteratedDeriv k (fun x => globalHeightRepresentativeTime φ hφ 0 x) z.2 =
        iteratedDeriv k (fun x => globalHeightRepresentativeTime φ hφ z.1 x) z.2
      rw [hTime]
  change Measurable F
  rw [← hSplit]
  exact hI.piecewise hS hG

theorem physicalKSGalileanVelocity_measurable (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (p s₀ : ℝ) :
    Measurable (Function.uncurry (physicalKSGalileanVelocity φ hφ p s₀)) := by
  let L := fun z : ℝ × ℝ => (z.1,z.2+p*(z.1-s₀))
  have hL : Continuous L := by unfold L; fun_prop
  let f := fun z : ℝ × ℝ => iteratedDeriv 1 (fun x => globalHeightRepresentativeTime φ hφ z.1 x) z.2
  have hf : Measurable f := physicalKSHeightComplexJet_measurable φ hφ 1 (by decide)
  have hR : Measurable (fun z => (f (L z)).re) := Complex.continuous_re.measurable.comp (hf.comp hL.measurable)
  exact (measurable_const.mul hR).sub measurable_const

theorem physicalKSGalileanLinearError_measurable (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (p s₀ : ℝ) :
    Measurable (fun z : ℝ × ℝ => physicalKSHeightLinearTerm φ hφ z.1 (z.2+p*(z.1-s₀))) := by
  let L := fun z : ℝ × ℝ => (z.1,z.2+p*(z.1-s₀))
  have hL : Continuous L := by unfold L; fun_prop
  let f := fun z : ℝ × ℝ => iteratedDeriv 2 (fun x => globalHeightRepresentativeTime φ hφ z.1 x) z.2
  let g := fun z : ℝ × ℝ => iteratedDeriv 4 (fun x => globalHeightRepresentativeTime φ hφ z.1 x) z.2
  have hf : Measurable f := physicalKSHeightComplexJet_measurable φ hφ 2 (by decide)
  have hg : Measurable g := physicalKSHeightComplexJet_measurable φ hφ 4 (by decide)
  have hR : Measurable (fun z => (f (L z)+g (L z)).re) :=
    Complex.continuous_re.measurable.comp ((hf.comp hL.measurable).add (hg.comp hL.measurable))
  exact measurable_const.mul hR


end KS.Stability
