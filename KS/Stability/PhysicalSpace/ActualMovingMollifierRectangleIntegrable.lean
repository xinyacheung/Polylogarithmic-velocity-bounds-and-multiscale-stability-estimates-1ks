import KS.Stability.PhysicalSpace.ActualMovingFiniteRectangleTime
import KS.Stability.PhysicalSpace.ActualFiniteRectangleFields
import KS.Stability.PhysicalSpace.ActualMovingMollifierKernelFields
import KS.Stability.FiniteIntervals.AncestorUniformTimeModulus

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators Topology

namespace KS.Stability

set_option maxHeartbeats 260000 in
/-- The actual density of the two-ended material equation is integrable
on the true finite receiving rectangle. All bounds are local to the
rectangle and its genuine measurable foot box. -/
theorem IsPhysicalLinearizedHeight.actual_moving_mollifier_rectangle_integrable
    {n : ℕ} (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s T : ℝ≥0) (hs : 0 < s)
    (P₀ : H1) (P : C(TimeInterval T,H1)) (hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P)
    (ε : ℝ) (hε : 0 < ε)
    (χ : ℝ → ℝ) (hχ : Continuous χ)
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (cur : PhysicalFiniteHeightLayer φ hφ)
    (c d : ℝ) (_hcd : c ≤ d) (ha : (s : ℝ) < cur.a) (hb : cur.b ≤ (s : ℝ)+T)
    (hBuf : Icc c d ⊆ Icc (cur.u+4*cur.age*(cur.L : ℝ)) (cur.v-4*cur.age*(cur.L : ℝ))) :
    let ρ := physicalLinearizedHeightMollifier ε hε
    Integrable (actualMovingFiniteRectangleDensity φ hφ s T P₀ P ρ χ j cur)
      ((volume.restrict (Ioc cur.a cur.b)).prod (volume.restrict (Ioc c d))) := by
  let ρ := physicalLinearizedHeightMollifier ε hε
  let a := cur.a
  let b := cur.b
  let h := cur.age
  let rect := Icc a b ×ˢ Icc c d
  let p := cur.speed
  let s₀ := cur.epoch
  let H := physicalKSGalileanHeight φ hφ p s₀
  let U := physicalKSGalileanVelocity φ hφ p s₀
  let f := finiteClippedEnvelopeGap H cur.hab cur.huv h
  let shift := fun z : ℝ × ℝ => z.2+p*(z.1-s₀)
  let e := fun z : ℝ × ℝ => physicalKSHeightLinearTerm φ hφ z.1 (shift z)
  let l := fun z : ℝ × ℝ => z.2-gapRayLength f (-1) z
  let r := fun z : ℝ × ℝ => z.2+gapRayLength f 1 z
  let w := fun z : ℝ × ℝ => (z.2-l z)/(r z-l z)
  let ec := fun z : ℝ × ℝ => (1-w z)*e (z.1,l z)+w z*e (z.1,r z)
  let D := fun z : ℝ × ℝ => deriv (fun y => f (z.1,y)) z.2
  let A := fun x t => ∑ i,(j i).observe p s₀ x t
  let Aₜ := fun z : ℝ × ℝ => deriv (A z.2) z.1
  let B := fun z : ℝ × ℝ => A z.2 z.1+cur.θ*f z/2
  let E := fun z => Real.exp (-B z)
  let V := linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ)
  let Y := fun z : ℝ × ℝ => E z*(χ z.2*V z.1 (shift z))
  let J := fun z : ℝ × ℝ => χ z.2*((linearizedHeightWeakRHS φ hφ s T P
      (centeredLinearizedHeightKernel ρ (shift z)) (z.1-s)).re+p*deriv (V z.1) (shift z))
  let G := finiteClippedEnvelopeGeometry H cur.hab cur.huv h
  let hCompact : IsCompact rect := isCompact_Icc.prod isCompact_Icc
  have haPos : 0 < a := (show 0 ≤ (s : ℝ) from s.property).trans_lt ha
  obtain ⟨hUB,heB,hEc,hDb,hGb⟩ :=
    cur.actual_finite_rectangle_fields c d haPos hBuf
  have hfc := (finiteClippedEnvelopeRays_measurable H cur.hab cur.huv cur.hAge cur.timeLip cur.spaceLip).1
  have hAC : Continuous (fun z : ℝ × ℝ => A z.2 z.1) :=
    continuous_finsetSum _ (fun i _ => (j i).observe_joint_continuous p s₀)
  have hAt : BoundedMeasurableOnRect rect Aₜ := by
    have hA' : Continuous (Function.uncurry A) := (hAC.comp continuous_swap).congr (by rintro ⟨x,t⟩; rfl)
    have hM : Measurable (fun z : ℝ × ℝ => deriv (A z.1) z.2) :=
      measurable_deriv_with_param (f := A) hA'
    have hSwap : Measurable ((fun z : ℝ × ℝ => deriv (A z.1) z.2) ∘ Prod.swap) :=
      hM.comp measurable_swap
    have hM' : Measurable Aₜ := hSwap
    obtain ⟨K,hK⟩ := physicalFiniteObservedLayers_uniform_time_lipschitz j p s₀
    refine ⟨Aₜ,hM',fun _ _ => rfl,(K : ℝ),K.coe_nonneg,?_⟩
    intro z _
    rw [←Real.norm_eq_abs]
    exact norm_deriv_le_of_lipschitz (x₀ := z.1) (hK z.2)
  have hBC : Continuous B := hAC.add (hfc.const_mul _ |>.div_const _)
  have hEC : Continuous E := Real.continuous_exp.comp hBC.neg
  have hΞ : Continuous (fun z : ℝ × ℝ => χ z.2) := hχ.comp continuous_snd
  obtain ⟨hVB,hJC⟩ :=
    hP.actual_moving_mollifier_kernel_fields φ hφ s T hs P₀ P ε hε χ hχ
      p s₀ a b c d cur.hab ha hb
  have hYC : ContinuousOn Y rect := hEC.continuousOn.mul (hΞ.continuousOn.mul hVB)
  have hEB := BoundedMeasurableOnRect.continuousOn hCompact hEC
  have hYB := BoundedMeasurableOnRect.of_continuousOn_compact hCompact hYC
  have hJB := BoundedMeasurableOnRect.of_continuousOn_compact hCompact hJC
  have hD₂ := (hDb.mul hDb).congr (fun z _ => (pow_two (D z)).symm)
  have hY₂ := (hYB.mul hYB).congr (fun z _ => (pow_two (Y z)).symm)
  have hDhalf : BoundedMeasurableOnRect rect (fun z => (D z)^2/2) :=
    (hD₂.mul (BoundedMeasurableOnRect.const (1/2))).congr (fun z _ => by ring)
  have hM := hAt.neg.add ((BoundedMeasurableOnRect.const (cur.θ/2)).mul
    ((hUB.mul hDb).sub ((heB.sub hEc).add hDhalf)))
  have hFull := (((hEB.mul hYB).mul hJB).add (hM.mul hY₂)).sub
    (((BoundedMeasurableOnRect.const (cur.θ/2)).mul hGb).mul hY₂)
  have hActual : BoundedMeasurableOnRect rect (actualMovingFiniteRectangleDensity φ hφ s T P₀ P ρ χ j cur) :=
    hFull.congr (by intro z _; rfl)
  exact hActual.integrable_on_restricted_product hCompact
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)


end KS.Stability
