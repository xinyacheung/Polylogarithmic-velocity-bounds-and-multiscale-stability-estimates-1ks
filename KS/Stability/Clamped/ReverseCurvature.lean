import KS.Stability.Clamped.ReverseApproximation
import KS.Stability.Clamped.WeakCurvature
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology
namespace KS.Stability
variable {T : ℝ≥0} {d : C(TimeInterval T, ℝ)} {hd : ∀ t, 0 < d t}
  {U : C(TimeInterval T × ℝ, ℝ)} {v e M : ℝ} {g : CellL2}

/-- Curvature is extracted from the same finite reverse sections and the
same ultrafilter as the trace; the width remains the actual reflected width. -/
theorem ReverseApproximation.weak_curvature
    (A : ReverseApproximation d hd U v e M g) :
    ∃ (V : TestFamily → C(TimeInterval T, CellL2)) (Z : TimeL2 T),
      (∀ S t, (V S t : ℝ → ℝ) =ᵐ[cellMeasure] fun y =>
        ∑ i, (A.sectionPath S).X t.val i * iteratedDeriv 2 ((A.sectionPath S).b i) y) ∧
      ‖Z‖ ≤ Real.sqrt ((‖d‖+1)^4 * Real.exp (max (1+M) 0*T.val) * ‖g‖^2) ∧
      ∀ ψ : TimeL2 T, Tendsto (fun S => inner ℝ (timeLift (V S)) ψ)
        testFilter (𝓝 (inner ℝ Z ψ)) := by
  have C (S : TestFamily) (i : Fin (A.sectionPath S).n) :
      Continuous (fun t : TimeInterval T => (A.sectionPath S).X t.val i) :=
    continuous_iff_continuousAt.mpr (fun t =>
      (A.ode S t i).continuousAt.comp continuous_subtype_val.continuousAt)
  choose V hV using fun S => cell_curvature_curve (A.sectionPath S) (C S)
  let θ := projIcc 0 T.val T.property
  let rev := timeReverse T
  let D := ‖d‖+1
  let k := 1+M
  let B := Real.sqrt (D^4 * Real.exp (max k 0*T.val) * ‖g‖^2)
  have hD : 0 < D := by dsimp [D]; positivity
  have bound (S : TestFamily) : ‖timeLift (V S)‖ ≤ B := by
    let P := A.sectionPath S
    let J := fun r => ‖V S (θ r)‖^2
    let E := fun r => ‖P.path r‖^2
    have hj : Continuous J := (((V S).continuous.comp continuous_projIcc).norm).pow 2
    have hdr : Continuous (fun r => (d (rev (θ r)))⁻¹) :=
      ((d.continuous.comp rev.continuous).comp continuous_projIcc).inv₀
        (fun r => (hd (rev (θ r))).ne')
    have hG : Continuous (fun r => Real.exp (-k*r) * ((d (rev (θ r)))⁻¹^4 * J r)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul ((hdr.pow 4).mul hj)
    have hE (t : ℝ) (ht : t ∈ Icc 0 T.val) :
        Real.exp (-k*t) * E t +
          (∫ r in (0:ℝ)..t, Real.exp (-k*r) * ((d (rev (θ r)))⁻¹^4 * J r)) ≤ ‖g‖^2 := by
      have hh := A.energy S ⟨t, ht⟩
      change Real.exp (-k*t) * E t +
        (∫ r in (0:ℝ)..t, Real.exp (-k*r) * sectionDiss P (d.comp rev) r) ≤ _ at hh
      have eqn (r : ℝ) : sectionDiss P (d.comp rev) r = (d (rev (θ r)))⁻¹^4 * J r :=
        congrArg (fun z : ℝ => (d (rev (θ r)))⁻¹^4 * z)
          (curvature_square (hV S) (θ r)).symm
      simpa only [eqn] using hh
    have H := (unweight_clamped_dissipation T.property hD
      (fun r => d (rev (θ r))) E J
      (fun r _ => ⟨hd _, (le_abs_self _).trans
        ((d.norm_coe_le_norm (rev (θ r))).trans (by dsimp [D]; linarith))⟩)
      (fun r _ => sq_nonneg _) (fun r _ => sq_nonneg _) (hj.intervalIntegrable ..)
      (hG.intervalIntegrable ..) hE).2
    apply Real.le_sqrt_of_sq_le
    rw [← real_inner_self_eq_norm_sq, time_inner]
    simpa only [real_inner_self_eq_norm_sq, J] using H
  obtain ⟨Z, hZ, h⟩ := hilbert_weak_limit testFilter
    (fun S => timeLift (V S)) B (Real.sqrt_nonneg _) bound
  exact ⟨V, Z, hV, hZ, h⟩

end KS.Stability
