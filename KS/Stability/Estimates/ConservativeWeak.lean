import KS.Stability.Estimates.ConservativeCopy

open MeasureTheory SchwartzMap LineDeriv Set
open scoped NNReal
namespace KS.Stability

theorem slope_test_commutes (ψ : Schwartz) :
    SchwartzMap.derivCLM ℂ ℂ (schwartzLinear 0 ψ) =
      schwartzLinear 0 (SchwartzMap.derivCLM ℂ ℂ ψ) := by
  simp [schwartzLinear,schwartzDerivative,map_sub]

/-- Fixed-Schwartz weak equation for a general L² conservative initial
slope directly from its true mild trajectory. -/
theorem conservative_weak (T : ℝ≥0) (u z : Trajectory T) (f : L2)
    (hz : z = slopeMap T u f z) (ψ : Schwartz) (t : TimeInterval T) :
    schwartzTestL2 ψ (z t)-schwartzTestL2 ψ f =
      ∫ x in (0:ℝ)..(t : ℝ), schwartzTestL2 (schwartzLinear 0 ψ) (trajectoryExtend T z x) +
        schwartzTestL1 (SchwartzMap.derivCLM ℂ ℂ ψ)
          (heightSourceExtend T (linearizedHeightSource T u z) x) := by
  let D := SchwartzMap.derivCLM ℂ ℂ
  let θ := schwartzLinear 0 ψ
  let P := linearizedHeightDuhamel T u z
  let q := linearizedHeightSource T u z
  let G := linearTrajectory 0 T f
  have H (η : Schwartz) (r : TimeInterval T) :
      schwartzTestL2 η (z r) = schwartzTestL2 η (G r)+schwartzTestL2 (D η) (P r) := by
    have hh := congrArg (fun F : 𝓢'(ℝ,ℂ) => F η) (distribution_derivative_linearizedHeightDuhamel T u z r)
    change (∂_{(1:ℝ)} (P r : 𝓢'(ℝ,ℂ))) η = schwartzTestL2 η (linearizedSlopeDuhamel T u z r) at hh
    rw [distribution_lineDerivOne_apply] at hh
    have h := congrArg (fun Z : Trajectory T => Z r) hz
    change z r = G r - linearizedSlopeDuhamel T u z r at h
    rw [h,map_sub,← hh,sub_neg_eq_add]
    rfl
  have hf : schwartzTestL2 ψ (G t)-schwartzTestL2 ψ f =
      ∫ x in (0:ℝ)..(t : ℝ), schwartzTestL2 θ (trajectoryExtend T G x) := by
    apply (schwartzTestL2_evolution_sub 0 ψ f (timeNNReal t)).trans
    apply intervalIntegral.integral_congr
    intro x hx
    change x ∈ uIcc (0:ℝ) t.val at hx
    change schwartzTestL2 θ (evolution 0 x.toNNReal f) = schwartzTestL2 θ (trajectoryExtend T G x)
    rw [uIcc_of_le t.property.1] at hx
    have hxT : x ∈ Icc (0:ℝ) T.val := ⟨hx.1,hx.2.trans t.property.2⟩
    rw [trajectoryExtend_of_mem T G x hxT]
    exact congrArg (fun r => schwartzTestL2 θ (evolution 0 r f)) (Real.toNNReal_of_nonneg hx.1)
  have hp := schwartzTestL2_heightIntegral_sub T q P
    (fun r => (linearizedHeightDuhamel_eq_sourceIntegral T u z r).1)
    (fun r => (linearizedHeightDuhamel_eq_sourceIntegral T u z r).2) (D ψ) t
  let A := fun x => schwartzTestL2 θ (trajectoryExtend T G x)
  let B := fun x => schwartzTestL2 (schwartzLinear 0 (D ψ)) (trajectoryExtend T P x)
  let C := fun x => schwartzTestL1 (D ψ) (heightSourceExtend T q x)
  have a : Continuous A := (schwartzTestL2 θ).continuous.comp (continuous_trajectoryExtend ..)
  have b : Continuous B := (schwartzTestL2 _).continuous.comp (continuous_trajectoryExtend ..)
  have c : Continuous C := (schwartzTestL1 _).continuous.comp (heightSourceExtend T q).continuous
  have he (x : ℝ) : schwartzTestL2 θ (trajectoryExtend T z x) + C x = A x+B x+C x := by
    have hh := H θ (projIcc 0 T.val T.property x)
    change schwartzTestL2 θ _ = schwartzTestL2 θ _+schwartzTestL2 (D θ) _ at hh
    dsimp only [θ,D] at hh
    rw [slope_test_commutes] at hh
    exact congrArg (· + C x) hh
  change _ = ∫ x in (0:ℝ)..(t : ℝ), schwartzTestL2 θ (trajectoryExtend T z x)+C x
  simp_rw [he]
  rw [intervalIntegral.integral_add (f := fun x => A x+B x) (g := C) ((a.add b).intervalIntegrable _ _) (c.intervalIntegrable _ _),
    intervalIntegral.integral_add (a.intervalIntegrable _ _) (b.intervalIntegrable _ _)]
  rw [H ψ t]
  change schwartzTestL2 ψ (G t)-schwartzTestL2 ψ f = ∫ x in (0:ℝ)..(t : ℝ), A x at hf
  change schwartzTestL2 (D ψ) (P t)-(∫ x in (0:ℝ)..(t : ℝ), C x) = ∫ x in (0:ℝ)..(t : ℝ), B x at hp
  linear_combination (norm := ring) hf + hp

end KS.Stability