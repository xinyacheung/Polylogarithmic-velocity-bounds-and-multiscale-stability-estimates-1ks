import KS.Stability.Clamped.GreenGenerator
import KS.Stability.Clamped.GreenTrace
import KS.Stability.Clamped.AdjointForce
import KS.Stability.Clamped.Separable
open Set MeasureTheory
open scoped NNReal InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}
theorem physical_green_trace (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t) (v e M : ℝ) (f : CellL2)
    (W : ClampedEvolution φ hφ s l d v e M f) (b c : C(TimeInterval T,CellCoeffs))
    (hc : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      b t y = -(v+e*y.val-physicalKSHeightSlope φ hφ (s+t.val) (l t+d t*y.val))/d t ∧
      c t y = deriv (physicalKSHeightSlope φ hφ (s+t.val)) (l t+d t*y.val)-e/(2*d t)) :
    GreenTrace (greenGenerator d hd b c) W.path f := by
  let : SecondCountableTopology CellL2 := cell_second_countable
  let A := greenGenerator d hd b c
  let θ := projIcc 0 T.val T.property
  let w := fun r => W.path (θ r)
  let B := Real.sqrt (Real.exp (max (1+M) 0*T.val)*‖f‖^2)
  have bound (t : TimeInterval T) : ‖W.path t‖ ≤ B := by
    refine (W.bound t).trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)))
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) t.property.1).trans
      (mul_le_mul_of_nonneg_left t.property.2 (le_max_right _ _))
  have hw (q : CellL2) : Continuous (fun r => inner ℝ (w r) q) :=
    (W.weakContinuous q).comp continuous_projIcc
  obtain ⟨_,hI⟩ := adjoint_force A w hw B (fun r => bound (θ r))
  refine ⟨W.initial,W.weakContinuous,⟨B,Real.sqrt_nonneg _,bound⟩,hI,fun t => ?_⟩
  exact resolvent_integral_of_dense cellRestrict cell_restrict_dense (fun r => A (θ r))
    w _ t.val t.property.1 (hI 0 t.val) (fun q => green_weak_data φ hφ s l d hd v e M f W b c hc q t)
end KS.Stability
