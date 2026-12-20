import KS.Stability.Localization.DyadicPrimitiveSup
import KS.Stability.FiniteIntervals.HLJointSlowJet
open Set MeasureTheory
open scoped BigOperators
namespace KS.Stability
/-- Actual compactly restricted square mass, with no global mass assumption. -/
theorem local_indicator_norm_sq (Ω : Set ℝ) (hm : MeasurableSet Ω)
    (u : ℝ → ℝ) (hu : MemLp (Ω.indicator u) 2 volume) :
    ‖hu.toLp (Ω.indicator u)‖^2=∫ z in Ω,(u z)^2 := by
  rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def,←integral_indicator hm]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp] with z hz
  change inner ℝ ((hu.toLp (Ω.indicator u)) z) ((hu.toLp (Ω.indicator u)) z)=_
  rw [hz,Real.inner_apply]
  by_cases h : z∈Ω <;> simp [h,pow_two]

/-- At each time slice the two dyadic suprema in the local interaction
estimate are bounded by true square integrals on one enlarged interval.
The windows in the two estimates may attain their maxima independently. -/
theorem local_dyadic_actual_slice (u : ℝ → ℝ) (smooth : ContDiff ℝ 2 u)
    (a b : ℝ) (s : Finset ℤ) (D : ℤ → Set (ℝ × ℝ))
    (hne : ∀ i∈s,(D i).Nonempty)
    (hw : ∀ i∈s,∀ z∈D i,((Real.sqrt 2)^i)^2≤z.2 ∧ z.2≤2*((Real.sqrt 2)^i)^2 ∧
      Ioc z.1 (z.1+z.2)⊆Icc a b) :
    let q := (Real.sqrt 2)⁻¹
    let C := 2*((1-q)⁻¹+(1-q)⁻¹*q)
    let A := fun (z : ℝ × ℝ) => ((∫ t in z.1..z.1+z.2,u t)/Real.sqrt z.2)^2
    let B := fun z : ℝ × ℝ => ((u (z.1+z.2)-u z.1)/Real.sqrt z.2)^2
    (∑ i∈s,sSup (A '' D i))≤C*(∫ z in Icc a b,(u z)^2) ∧
    (∑ i∈s,sSup (B '' D i))≤C*(∫ z in Icc a b,(deriv u z)^2) := by
  intro q C A B
  have lp : 1<Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have I (f : ℝ → ℝ) (cf : Continuous f) : MemLp f 2 (volume.restrict (Icc a b)) :=
    (memLp_two_iff_integrable_sq cf.aestronglyMeasurable).mpr ((cf.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
  have N (f : ℝ → ℝ) (cf : Continuous f) : MemLp ((Icc a b).indicator f) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr (I f cf)
  have bound (f : ℝ → ℝ) (cf : Continuous f) := local_dyadic_primitive_sup (Icc a b) measurableSet_Icc
    f (N f cf) s D (Real.sqrt 2) 2 lp (by norm_num) hne hw
  have U := bound u smooth.continuous
  rw [local_indicator_norm_sq _ measurableSet_Icc] at U
  have du := smooth.continuous_deriv (by norm_num)
  have V := bound (deriv u) du
  rw [local_indicator_norm_sq _ measurableSet_Icc] at V
  change (∑ i∈s,sSup ((fun z : ℝ × ℝ => ((∫ t in z.1..z.1+z.2,deriv u t)/Real.sqrt z.2)^2) '' D i))≤_ at V
  have ft (z : ℝ × ℝ) : (∫ t in z.1..z.1+z.2,deriv u t)=u (z.1+z.2)-u z.1 :=
    intervalIntegral.integral_deriv_eq_sub (fun x _ => smooth.differentiable (by norm_num) x) (du.intervalIntegrable _ _)
  simp only [ft] at V
  exact ⟨U,V⟩
end KS.Stability



