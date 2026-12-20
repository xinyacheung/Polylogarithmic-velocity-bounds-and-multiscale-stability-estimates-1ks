import KS.Stability.Clamped.GalerkinVolterra
open Set MeasureTheory
open scoped NNReal
namespace KS.Stability
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {T : ℝ≥0}

/-- Global finite-section trajectory on the entire supplied closed window. -/
theorem galerkin_evolution (A : C(TimeInterval T,E →L[ℝ] E)) (f : E) :
    ∃ X : ℝ → E, X 0 = f ∧ ∀ t : TimeInterval T, HasDerivAt X (A t (X t.val)) t.val := by
  let rate := 2*(‖A‖+1)
  have hc := galerkin_contract A rate f (by dsimp [rate]; positivity) (by dsimp [rate]; linarith)
  let v := hc.fixedPoint (galerkinPicard A rate f)
  let G := galerkinSource A rate v
  let X := fun t : ℝ => f+∫ s in (0:ℝ)..t,G s
  refine ⟨X, by simp [X], ?_⟩
  intro t
  have eqv : Real.exp (-rate*t.val) • X t.val = v t :=
    congrArg (fun w : C(TimeInterval T,E) => w t) hc.fixedPoint_isFixedPt.eq
  have eqG : G t.val = A t (X t.val) := by
    change Real.exp (rate*t.val) • A (projIcc 0 T.val T.property t.val) (v _) = _
    rw [projIcc_of_mem T.property t.property]
    change Real.exp (rate*t.val) • A t (v t) = _
    rw [← eqv,map_smul,smul_smul,← Real.exp_add]
    simp
  rw [← eqG]
  exact (intervalIntegral.integral_hasDerivAt_right (G.continuous.intervalIntegrable (μ := volume) 0 t.val)
    (G.continuous.stronglyMeasurableAtFilter volume _) G.continuous.continuousAt).const_add f

end KS.Stability