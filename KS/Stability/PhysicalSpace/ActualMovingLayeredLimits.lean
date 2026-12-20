import KS.Stability.PhysicalSpace.ActualMovingEndpointLimit
import KS.Stability.PhysicalSpace.ActualMovingDriftLimit
import KS.Stability.Estimates.MovingActualGeometricCoefficient

open Set Filter MeasureTheory SchwartzMap LineDeriv
open scoped NNReal ENNReal BigOperators Topology

namespace KS.Stability

noncomputable def physicalFiniteObservedLayers_energy_weight
    {n : ℕ} {φ : H1} {hφ} (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
    (p s₀ : ℝ) (χ : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.exp (-2*(∑ i,(j i).observe p s₀ z.2 z.1))*(χ z.2)^2

/-- All true finite layers are observed in the same frame and counted
once in the positive energy multiplier. -/
theorem physicalFiniteObservedLayers_energy_weight_measurable_bound
    {n : ℕ} {φ : H1} {hφ} (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
    (hθ : ∀ i, 0 ≤ (j i).θ) (p s₀ : ℝ) (χ : ℝ → ℝ)
    (hχ : Measurable χ) (hχB : ∀ x, |χ x| ≤ 1) :
    let W := physicalFiniteObservedLayers_energy_weight j p s₀ χ
    Measurable W ∧ ∀ z, |W z| ≤ 1 := by
  dsimp only
  let B := fun z : ℝ × ℝ => ∑ i,(j i).observe p s₀ z.2 z.1
  have hB : Continuous B := continuous_finsetSum _ (fun i _ => (j i).observe_joint_continuous p s₀)
  constructor
  · exact (Real.continuous_exp.measurable.comp (measurable_const.mul hB.measurable)).mul
      ((hχ.comp measurable_snd).pow_const 2)
  · intro z
    have H : 0 ≤ B z := Finset.sum_nonneg fun i _ => (j i).observe_nonneg (hθ i) p s₀ z.2 z.1
    have he : Real.exp (-2*B z) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [H])
    have hχ₀ : (χ z.2)^2 ≤ 1 := by
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hχB z.2) 2
    change |Real.exp (-2*B z)*(χ z.2)^2| ≤ _
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul he hχ₀ (by positivity) zero_le_one).trans_eq (one_mul _)

/-- Both actual endpoints of the finite-layer energy can be unmollified
with the very same sum of physical finite observations and cutoff. -/
theorem IsPhysicalLinearizedHeight.actual_moving_layered_endpoint_limit {n : ℕ}
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T,H1)) (hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P)
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (hθ : ∀ i, 0 ≤ (j i).θ)
    (t : TimeInterval T) (p s₀ : ℝ) (χ : ℝ → ℝ) (hχ : Measurable χ) (hχB : ∀ x, |χ x| ≤ 1) :
    let a := (s : ℝ)+(t : ℝ)
    let W := fun x => physicalFiniteObservedLayers_energy_weight j p s₀ χ (a,x)
    let ε := fun i : ℕ => (((i : ℝ)+1)⁻¹)
    let ρ := fun i => physicalLinearizedHeightMollifier (ε i) (by dsimp [ε]; positivity)
    let V := fun i => linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel (ρ i)) a
    Tendsto (fun i => ∫ x,W x*(V i (x+p*(a-s₀)))^2) atTop
      (𝓝 (∫ x,W x*((h1Representative (P t) (x+p*(a-s₀))).re)^2)) := by
  dsimp only
  let a := (s : ℝ)+(t : ℝ)
  let W := fun x => physicalFiniteObservedLayers_energy_weight j p s₀ χ (a,x)
  obtain ⟨hW,hWb⟩ := physicalFiniteObservedLayers_energy_weight_measurable_bound j hθ p s₀ χ hχ hχB
  have H : MemLp W ∞ volume :=
    memLp_top_of_bound (hW.comp measurable_prodMk_left).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hWb (a,x))
  exact hP.actual_moving_endpoint_sq_limit φ hφ s T P₀ P t p s₀ W H

/-- The finite-layer energy coefficient also multiplies the same
moving drift commutator, which tends to zero on the actual slab. -/
theorem IsPhysicalLinearizedHeight.actual_moving_layered_drift_vanish {n : ℕ}
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T,H1)) (hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P)
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (hθ : ∀ i, 0 ≤ (j i).θ)
    (a₀ b₀ : TimeInterval T) (ha₀ : 0 < (a₀ : ℝ)) (hab₀ : (a₀ : ℝ) ≤ b₀)
    (p s₀ : ℝ) (χ : ℝ → ℝ) (hχ : Measurable χ) (hχB : ∀ x, |χ x| ≤ 1) :
    let W := physicalFiniteObservedLayers_energy_weight j p s₀ χ
    let a := (s : ℝ)+(a₀ : ℝ)
    let b := (s : ℝ)+(b₀ : ℝ)
    let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc a b)).prod volume
    let x := fun z : ℝ × ℝ => z.2+p*(z.1-s₀)
    let u := fun t => projIcc 0 (T : ℝ) T.property (t-s)
    let ε := fun i : ℕ => (((i : ℝ)+1)⁻¹)
    let ρ := fun i => physicalLinearizedHeightMollifier (ε i) (by dsimp [ε]; positivity)
    let V := fun i => linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel (ρ i))
    let J := fun i (z : ℝ × ℝ) => V i ((s : ℝ)+(u z.1 : ℝ)) (x z)
    let C := fun i (z : ℝ × ℝ) => centeredLinearizedHeightDriftError (ρ i)
      (physicalKSHeightSlope φ hφ z.1) (fun y => ((h1D1 (P (u z.1))) y).re) (x z)
    Tendsto (fun i => ∫ z,W z*J i z*C i z ∂μ) atTop (𝓝 0) := by
  dsimp only
  obtain ⟨hW,hWb⟩ := physicalFiniteObservedLayers_energy_weight_measurable_bound j hθ p s₀ χ hχ hχB
  exact hP.moving_drift_pairing_tendsto_zero φ hφ s T P₀ P p s₀ a₀ b₀ ha₀ hab₀
    (physicalFiniteObservedLayers_energy_weight j p s₀ χ) hW hWb


end KS.Stability
