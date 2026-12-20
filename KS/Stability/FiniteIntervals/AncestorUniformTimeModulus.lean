import KS.Stability.FiniteIntervals.AncestorTimeCoefficient

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators

namespace KS.Stability

/-- All observed slices of one finite layer have the same actual time
modulus. No differentiability of any moving foot is required. -/
theorem PhysicalFiniteHeightLayer.observe_uniform_time_lipschitz {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) (p s₀ : ℝ) :
    ∃ C : NNReal, ∀ x, LipschitzWith C (j.observe p s₀ x) := by
  let C : NNReal := ⟨|j.θ/2| * (2*(j.K : ℝ)+2*(j.L : ℝ)*|p-j.speed|),by positivity⟩
  refine ⟨C,?_⟩
  intro x
  let H := physicalKSGalileanHeight φ hφ j.speed j.epoch
  let f := finiteClippedEnvelopeGap H j.hab j.huv j.age
  let y := fun t => x+p*(t-s₀)-j.speed*(t-j.epoch)
  let K : NNReal := ⟨|j.θ/2| * (2*(j.K : ℝ)+2*(j.L : ℝ)*|p-j.speed|),by positivity⟩
  have H₀ : LipschitzWith K (j.observe p s₀ x) := by
    apply LipschitzWith.of_dist_le_mul
    intro t r
    have hX := finiteClippedEnvelopeGap_space_lipschitz H j.hab j.huv j.hAge j.L.coe_nonneg
      j.spaceLip t (y t) (y r)
    have hT := (finiteClippedEnvelopeGap_time_lipschitz (x := y r) H j.hab j.huv
      j.hAge j.timeLip j.spaceLip).dist_le_mul t r
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_add] at hT
    change |f (t,y r)-f (r,y r)| ≤ _ at hT
    change |f (t,y t)-f (t,y r)| ≤ _ at hX
    have hY : |y t-y r|=|p-j.speed| * |t-r| := by
      rw [show y t-y r=(p-j.speed)*(t-r) by dsimp [y]; ring,abs_mul]
    rw [hY] at hX
    rw [Real.dist_eq,Real.dist_eq]
    change |j.θ/2*f (t,y t)-j.θ/2*f (r,y r)| ≤
      (|j.θ/2| * (2*(j.K : ℝ)+2*(j.L : ℝ)*|p-j.speed|))*|t-r|
    rw [←mul_sub,abs_mul]
    have hA := calc
      |f (t,y t)-f (r,y r)| =
          |(f (t,y t)-f (t,y r))+(f (t,y r)-f (r,y r))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add hX hT
    exact (mul_le_mul_of_nonneg_left hA (abs_nonneg _)).trans_eq (by ring)
  exact H₀

/-- The uniform time modulus also bounds the derivative of the sum
where individual layer derivatives could fail to exist. -/
theorem physicalFiniteObservedLayers_uniform_time_lipschitz {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (p s₀ : ℝ) :
    ∃ C : NNReal, ∀ x, LipschitzWith C (fun t => ∑ i,(j i).observe p s₀ x t) := by
  have H (i : Fin n) := (j i).observe_uniform_time_lipschitz p s₀
  choose K hK using H
  refine ⟨∑ i,K i,?_⟩
  intro x
  apply LipschitzWith.of_dist_le_mul
  intro t r
  rw [Real.dist_eq,Real.dist_eq,← Finset.sum_sub_distrib,NNReal.coe_sum,Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
    simpa only [Real.dist_eq] using (hK i x).dist_le_mul t r)


end KS.Stability
