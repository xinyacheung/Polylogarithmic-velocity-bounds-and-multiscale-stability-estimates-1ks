import KS.Stability.PhysicalSpace.ActualFiniteMaterialAbsorption
import KS.Stability.Estimates.CompactMeasureRepresentative
import KS.Stability.FiniteIntervals.ClippedFeetBounds
import Mathlib.Analysis.Calculus.FDeriv.Measurable

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators

namespace KS.Stability

/-- The unclipped-in-amplitude gap representative is jointly
continuous in any descendant straight frame. -/
theorem PhysicalFiniteHeightLayer.bareObservation_continuous {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) (p s₀ : ℝ) :
    Continuous (fun z : ℝ × ℝ => j.bareObservation p s₀ z.1 z.2) := by
  obtain ⟨hC,_,_⟩ := finiteClippedEnvelopeRays_measurable
    (physicalKSGalileanHeight φ hφ j.speed j.epoch) j.hab j.huv j.hAge j.timeLip j.spaceLip
  have hmap : Continuous (fun z : ℝ × ℝ =>
      (z.1,z.2+p*(z.1-s₀)-j.speed*(z.1-j.epoch))) := by fun_prop
  exact hC.comp hmap

/-- The measured physical slope of each gap is bounded by the
actual height Lipschitz bound, including where the spatial derivative
is interpreted as the total Lebesgue representative. -/
theorem PhysicalFiniteHeightLayer.observedGapSlope_bounded {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) (p s₀ : ℝ) (S : Set (ℝ × ℝ)) :
    BoundedMeasurableOnRect S (fun z => deriv (j.bareObservation p s₀ z.1) z.2) := by
  let D := fun z : ℝ × ℝ => deriv (j.bareObservation p s₀ z.1) z.2
  have hC : Continuous (Function.uncurry (j.bareObservation p s₀)) :=
    (j.bareObservation_continuous p s₀).congr (by rintro ⟨t,x⟩; rfl)
  have hM : Measurable D := measurable_deriv_with_param (f := j.bareObservation p s₀) hC
  exact ⟨D,hM,fun _ _ => rfl,2*(j.L : ℝ),by positivity,
    fun z _ => j.bareObservation_deriv_bound p s₀ z.1 z.2⟩

/-- The nonnegative physical geometry belongs to the same true finite
ancestor rectangle. Its bound comes from the actual two ray lengths. -/
theorem PhysicalFiniteHeightLayer.observedGeometry_bounded {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) (p s₀ : ℝ) {S : Set (ℝ × ℝ)}
    (ht : ∀ z ∈ S, z.1 ∈ Icc j.a j.b) :
    BoundedMeasurableOnRect S (fun z => j.observedGeometry p s₀ z.1 z.2) := by
  let H := physicalKSGalileanHeight φ hφ j.speed j.epoch
  let f := finiteClippedEnvelopeGap H j.hab j.huv j.age
  let T := fun z : ℝ × ℝ => (z.1,z.2+p*(z.1-s₀)-j.speed*(z.1-j.epoch))
  let G := fun z : ℝ × ℝ => j.observedGeometry p s₀ z.1 z.2
  have hT : Continuous T := by unfold T; fun_prop
  have hG : Measurable G :=
    (finiteClippedEnvelopeGeometry_measurable H j.hab j.huv j.hAge j.timeLip j.spaceLip).2.comp hT.measurable
  refine ⟨G,hG,fun _ _ => rfl,8*(j.L : ℝ)^2,by positivity,?_⟩
  intro z hz
  let y := (T z).2
  have H := finiteClippedEnvelopeFeet_bounds j.hab j.huv j.hAge j.L.coe_nonneg
    (t := z.1) (x := y) (ht z hz) j.spaceLip
  have h₁ : 0 ≤ gapRayLength f (-1) (z.1,y) ∧ gapRayLength f (-1) (z.1,y) ≤ 4*j.age*(j.L : ℝ) :=
    ⟨by linarith only [H.1.2],by linarith only [H.1.1]⟩
  have h₂ : 0 ≤ gapRayLength f 1 (z.1,y) ∧ gapRayLength f 1 (z.1,y) ≤ 4*j.age*(j.L : ℝ) :=
    ⟨by linarith only [H.2.1],by linarith only [H.2.2]⟩
  have ha := j.hAge
  have hPos : 0 < 2*j.age^2 := by positivity
  change |gapRayLength f (-1) (z.1,y)*gapRayLength f 1 (z.1,y)/(2*j.age^2)| ≤ _
  rw [abs_of_nonneg (div_nonneg (mul_nonneg h₁.1 h₂.1) hPos.le)]
  apply (div_le_iff₀ hPos).2
  exact (mul_le_mul h₁.2 h₂.2 h₂.1 (by positivity)).trans_eq (by ring)

theorem BoundedMeasurableOnRect.finset_sum
    {ι : Type*} {S : Set (ℝ × ℝ)} (I : Finset ι) (D : ι → ℝ × ℝ → ℝ)
    (hD : ∀ i ∈ I, BoundedMeasurableOnRect S (D i)) :
    BoundedMeasurableOnRect S (fun z => ∑ i ∈ I,D i z) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (BoundedMeasurableOnRect.const (S := S) 0)
  | insert i I hi hI =>
    simp only [Finset.sum_insert hi]
    exact (hD i (Finset.mem_insert_self _ _)).add
      (hI (fun j hj => hD j (Finset.mem_insert_of_mem hj)))

theorem BoundedMeasurableOnRect.indicator
    {S A : Set (ℝ × ℝ)} {D : ℝ × ℝ → ℝ}
    (hD : BoundedMeasurableOnRect S D) (hA : MeasurableSet A) :
    BoundedMeasurableOnRect S (A.indicator D) := by
  obtain ⟨f,hf,he,K,hK,hb⟩ := hD
  refine ⟨A.indicator f,hf.indicator hA,?_,K,hK,?_⟩
  · intro z hz
    by_cases h : z ∈ A
    · simpa only [indicator_of_mem h] using he hz
    · simp only [indicator_of_notMem h]
  · intro z hz
    by_cases h : z ∈ A
    · simpa only [indicator_of_mem h] using hb z hz
    · simpa only [indicator_of_notMem h,abs_zero] using hK


end KS.Stability
