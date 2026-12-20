import KS.Stability.PhysicalSpace.LinearizedHeightMild

open MeasureTheory SchwartzMap
open scoped NNReal

namespace KS.Stability

/-- The actual polarized zero-order source, on the same pair of trajectories as the slope map. -/
noncomputable def linearizedHeightSource (T : ℝ≥0) (u z : Trajectory T) : C(TimeInterval T, L1) :=
  heightSquareSource T (u + z) - heightSquareSource T u - heightSquareSource T z

theorem heightSourceExtend_linearizedHeightSource (T : ℝ≥0) (u z : Trajectory T) (s : ℝ) :
    heightSourceExtend T (linearizedHeightSource T u z) s =
      productL1 (trajectoryExtend T u s) (trajectoryExtend T z s) +
        productL1 (trajectoryExtend T z s) (trajectoryExtend T u s) := by
  let a := trajectoryExtend T u s
  let b := trajectoryExtend T z s
  change productL1 (a + b) (a + b) - productL1 a a - productL1 b b = _
  change productL1 (a + b) (a + b) - productL1 a a - productL1 b b =
    productL1 a b + productL1 b a
  simp only [map_add, _root_.add_apply]
  abel

theorem heightSourceIntegrand_sub_source (T : ℝ≥0) (u v : C(TimeInterval T, L1))
    (t : TimeInterval T) (s : ℝ) :
    heightSourceIntegrand T (u - v) t s =
      heightSourceIntegrand T u t s - heightSourceIntegrand T v t s := by
  by_cases hs : s < (t : ℝ)
  · rw [heightSourceIntegrand_of_lt _ _ _ _ hs, heightSourceIntegrand_of_lt _ _ _ _ hs,
      heightSourceIntegrand_of_lt _ _ _ _ hs]
    have h : heightSourceExtend T (u - v) s =
        heightSourceExtend T u s - heightSourceExtend T v s := rfl
    rw [h, map_sub]
  · have hts := le_of_not_gt hs
    simp only [heightSourceIntegrand_of_ge _ _ _ _ hts, sub_zero]

theorem linearizedHeightDuhamel_eq_sourceIntegral (T : ℝ≥0) (u z : Trajectory T) (t : TimeInterval T) :
    IntervalIntegrable (heightSourceIntegrand T (linearizedHeightSource T u z) t) volume 0 (t : ℝ) ∧
      linearizedHeightDuhamel T u z t =
        ∫ s : ℝ in 0..(t : ℝ), heightSourceIntegrand T (linearizedHeightSource T u z) t s := by
  let f := heightSourceIntegrand T (heightSquareSource T (u + z)) t
  let g := heightSourceIntegrand T (heightSquareSource T u) t
  let j := heightSourceIntegrand T (heightSquareSource T z) t
  have he : heightSourceIntegrand T (linearizedHeightSource T u z) t =
      fun s => f s - g s - j s := by
    funext s
    simp only [linearizedHeightSource, heightSourceIntegrand_sub_source, f, g, j]
  have hi := intervalIntegrable_heightSquareSourceIntegrand T (u + z) t
  have hj := intervalIntegrable_heightSquareSourceIntegrand T u t
  have hk := intervalIntegrable_heightSquareSourceIntegrand T z t
  have h₁ : IntervalIntegrable f volume 0 (t : ℝ) := hi
  have h₂ : IntervalIntegrable g volume 0 (t : ℝ) := hj
  have h₃ : IntervalIntegrable j volume 0 (t : ℝ) := hk
  rw [he]
  refine ⟨(h₁.sub h₂).sub h₃, ?_⟩
  have hh : (∫ s : ℝ in 0..(t : ℝ), f s - g s - j s) =
      (∫ s : ℝ in 0..(t : ℝ), f s) - (∫ s : ℝ in 0..(t : ℝ), g s) -
        ∫ s : ℝ in 0..(t : ℝ), j s := by
    have hz : (∫ s : ℝ in 0..(t : ℝ), f s - g s) =
        (∫ s : ℝ in 0..(t : ℝ), f s) - ∫ s : ℝ in 0..(t : ℝ), g s := intervalIntegral.integral_sub h₁ h₂
    exact (intervalIntegral.integral_sub (h₁.sub h₂) h₃).trans
      (congrArg (fun w : L2 => w - ∫ s : ℝ in 0..(t : ℝ), j s) hz)
  rw [hh]
  change heightDuhamelTrajectory T (u + z) t - heightDuhamelTrajectory T u t -
    heightDuhamelTrajectory T z t = _
  rw [heightDuhamelTrajectory_eq_sourceIntegral, heightDuhamelTrajectory_eq_sourceIntegral,
    heightDuhamelTrajectory_eq_sourceIntegral]

/-- Testing the constructed mild primitive gives the linearized height equation with the
two true mixed products, rather than an independent forcing input. -/
theorem linearizedHeight_mild_schwartz_integral
    (T : ℝ≥0) (u z : Trajectory T) (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : ∀ t, h1ToL2 (P t) =
       (linearTrajectory 0 T (h1ToL2 P₀) - linearizedHeightDuhamel T u z) t)
    (hP₁ : ∀ t, h1D1 (P t) = z t) (ψ : Schwartz) (t : TimeInterval T) :
    schwartzTestL2 ψ (h1ToL2 (P t)) - schwartzTestL2 ψ (h1ToL2 P₀) =
      ∫ s : ℝ in 0..(t : ℝ),
        let r := Set.projIcc 0 (T : ℝ) T.property s
        schwartzTestL2 (schwartzLinear 0 ψ) (h1ToL2 (P r)) -
          schwartzTestL1 ψ (productL1 (u r) (h1D1 (P r)) + productL1 (h1D1 (P r)) (u r)) := by
  rw [hP t, schwartzTestL2_heightFormula_sub T (linearizedHeightSource T u z)
    (linearizedHeightDuhamel T u z) (fun r => (linearizedHeightDuhamel_eq_sourceIntegral T u z r).1)
    (fun r => (linearizedHeightDuhamel_eq_sourceIntegral T u z r).2)]
  apply intervalIntegral.integral_congr
  intro s _
  let r := Set.projIcc (0 : ℝ) (T : ℝ) T.property s
  change schwartzTestL2 (schwartzLinear 0 ψ)
      (trajectoryExtend T (linearTrajectory 0 T (h1ToL2 P₀) - linearizedHeightDuhamel T u z) s) -
    schwartzTestL1 ψ (heightSourceExtend T (linearizedHeightSource T u z) s) =
      schwartzTestL2 (schwartzLinear 0 ψ) (h1ToL2 (P r)) -
        schwartzTestL1 ψ (productL1 (u r) (h1D1 (P r)) + productL1 (h1D1 (P r)) (u r))
  rw [heightSourceExtend_linearizedHeightSource, hP r, hP₁ r]
  rfl

/-- For the actual shifted KS background there is a positive common step on which
the real H¹ primitive satisfies the fixed-Schwartz linearized equation. -/
theorem exists_actualKS_linearizedHeight_weak_short (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s : ℝ≥0) :
    ∃ T : ℝ≥0, 0 < T ∧ ∀ (P₀ : H1), star (h1ToL2 P₀) = h1ToL2 P₀ →
      let u := shiftedKSHeightSlope φ₀ hφ s T
      ∃ (z : Trajectory T) (P : C(TimeInterval T, H1)), RealTrajectory T z ∧
        z = linearTrajectory 0 T (h1D1 P₀) - linearizedSlopeDuhamel T u z ∧
        P (initialTime T) = P₀ ∧ (∀ t, h1D1 (P t) = z t) ∧
        (∀ t, star (h1ToL2 (P t)) = h1ToL2 (P t)) ∧ ∀ (ψ : Schwartz) (t : TimeInterval T),
          schwartzTestL2 ψ (h1ToL2 (P t)) - schwartzTestL2 ψ (h1ToL2 P₀) =
          ∫ r' : ℝ in 0..(t : ℝ),
            let r := Set.projIcc 0 (T : ℝ) T.property r'
            schwartzTestL2 (schwartzLinear 0 ψ) (h1ToL2 (P r)) -
              schwartzTestL1 ψ (productL1 (u r) (h1D1 (P r)) + productL1 (h1D1 (P r)) (u r)) := by
  obtain ⟨T, ht, h⟩ := exists_actualKS_linearizedHeight_mild_short φ₀ hφ s
  refine ⟨T, ht, fun P₀ hP₀ => ?_⟩
  obtain ⟨z, P, hz, hm, hinit, hdz, hl, hr⟩ := h P₀ hP₀
  exact ⟨z, P, hz, hm, hinit, hdz, hr,
    linearizedHeight_mild_schwartz_integral T _ z P₀ P hl hdz⟩

end KS.Stability
