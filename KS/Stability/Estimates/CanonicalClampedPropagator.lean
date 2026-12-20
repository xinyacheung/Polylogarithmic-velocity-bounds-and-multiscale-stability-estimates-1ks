import KS.Stability.Clamped.GreenUnique
import KS.Stability.Clamped.PhysicalGreenTrace
open Set MeasureTheory
open scoped NNReal
namespace KS.Stability
variable {T : ℝ≥0}

/-- Evaluation of the clamped evolution at a fixed time is a bounded linear
operator on the full physical interval L² space, independent of the selected weak solution. -/
theorem canonical_clamped_propagator (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (hs : 0<s) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t) (v e M : ℝ)
    (hM : ∀ t : TimeInterval T,∀ y ∈ Icc (0:ℝ) 1,
      deriv (physicalKSHeightSlope φ hφ (s+t.val)) (l t+d t*y) ≤ M) :
    ∃ S : TimeInterval T → CellL2 →L[ℝ] CellL2,
      (∀ f (W : ClampedEvolution φ hφ s l d v e M f) t,S t f = W.path t) ∧
      ∀ t,‖S t‖ ≤ Real.sqrt (Real.exp ((1+M)*t.val)) := by
  classical
  let W := fun f => (actual_clamped_energy_solution φ hφ s hs l d hd v e M hM f).some
  obtain ⟨b,c,hc⟩ := clamped_lower_coefficients φ hφ s hs l d hd v e
  let A := greenGenerator d hd b c
  have law (f) (V : ClampedEvolution φ hφ s l d v e M f) : GreenTrace A V.path f :=
    physical_green_trace φ hφ s l d hd v e M f V b c hc
  have sub (f g : CellL2) : (W (f-g)).path = fun t => (W f).path t-(W g).path t :=
    green_unique_trace d hd b c (law _ _) ((law _ (W f)).sub (law _ (W g)))
  have add (f g : CellL2) (t : TimeInterval T) :
      (W (f+g)).path t=(W f).path t+(W g).path t := by
    have H := congrFun (sub (f+g) g) t
    rw [add_sub_cancel_right] at H
    exact (eq_add_of_sub_eq H.symm)
  have smul (a : ℝ) (f : CellL2) : (W (a • f)).path = fun t => a • (W f).path t :=
    green_unique_trace d hd b c (law _ _) ((law _ (W f)).smul a)
  let L (t : TimeInterval T) : CellL2 →ₗ[ℝ] CellL2 :=
    { toFun := fun f => (W f).path t
      map_add' := fun f g => add f g t
      map_smul' := fun a f => congrFun (smul a f) t }
  let K := fun t : TimeInterval T => Real.sqrt (Real.exp ((1+M)*t.val))
  have bound (t : TimeInterval T) (f : CellL2) : ‖L t f‖ ≤ K t*‖f‖ := by
    change ‖(W f).path t‖ ≤ _
    simpa only [Real.sqrt_mul (Real.exp_pos _).le,Real.sqrt_sq (norm_nonneg _),K] using (W f).bound t
  let S := fun t => (L t).mkContinuous (K t) (bound t)
  refine ⟨S,fun f V t => ?_,fun t => (L t).mkContinuous_norm_le (Real.sqrt_nonneg _) (bound t)⟩
  exact congrFun (green_unique_trace d hd b c (law _ (W f)) (law _ V)) t

end KS.Stability