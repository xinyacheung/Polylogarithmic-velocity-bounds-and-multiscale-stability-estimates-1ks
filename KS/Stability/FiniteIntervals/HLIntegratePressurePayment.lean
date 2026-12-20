import KS.Stability.FiniteIntervals.HLPressureBoundaryIntegral
import KS.Stability.FiniteIntervals.HLTrueMeanCurrent
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Eliminate a pressure flux one actual space slice at a time. Joint
regularity of the differentiated flux is unnecessary for this passage. -/
theorem finite_HL_integrate_pressure_payment {a b l h m V D ν η eps temp : ℝ}
    (ab : a≤b) (lh : l≤h) (u w psix edge lhs rhs : ℝ → ℝ → ℝ)
    (hu : ∀ t∈Icc a b,ContDiff ℝ 3 (u t)) (hw : ∀ t∈Icc a b,ContDiff ℝ 1 (w t))
    (hs : ∀ t∈Icc a b,ContDiff ℝ 1 (psix t)) (bx : ∀ t∈Icc a b,w t l=0 ∧ w t h=0) :
    let S := Icc a b ×ˢ Icc l h
    let J := fun t x => hLPressureFlux (u t) (psix t) x m V D ν η eps temp
    let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc l h))
    ContinuousOn (Function.uncurry lhs) S → ContinuousOn (Function.uncurry rhs) S →
    ContinuousOn (Function.uncurry edge) S → ContinuousOn (Function.uncurry J) S →
    (∀ t∈Icc a b,∀ z∈Icc l h,lhs t z≤rhs t z+
      finiteProtectedHLPressureBoundary (u t) (w t) (psix t) z m V D ν η eps temp (edge t z)) →
    (∫ z,lhs z.1 z.2 ∂μ)≤(∫ z,rhs z.1 z.2-edge z.1 z.2*J z.1 z.2 ∂μ) := by
  intro S J μ cL cR cE cJ pay
  have slice (t) (ht : t∈Icc a b) :
      (∫ z in l..h,lhs t z)≤∫ z in l..h,rhs t z-edge t z*J t z := by
    have cs (f : ℝ → ℝ → ℝ) (cf : ContinuousOn (Function.uncurry f) S) : ContinuousOn (f t) (Icc l h) :=
      cf.comp (continuous_const.prodMk continuous_id).continuousOn (fun z hz => ⟨ht,hz⟩)
    have hI := (cs rhs cR).intervalIntegrable_of_Icc lh (μ:=volume)
    have hE := ((cs edge cE).mul (cs J cJ)).intervalIntegrable_of_Icc lh (μ:=volume)
    have Cw : ContDiff ℝ 1 (fun z => w t z*J t z) := by
      have u₀ : ContDiff ℝ 1 (u t) := (hu t ht).of_le (by norm_num)
      have u₁ : ContDiff ℝ 2 (deriv (u t)) := (hu t ht).deriv'
      have u₂ : ContDiff ℝ 1 (iteratedDeriv 2 (u t)) := by
        rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one]; exact u₁.deriv'
      have u₁' : ContDiff ℝ 1 (deriv (u t)) := u₁.of_le (by norm_num)
      have Hψ := hs t ht
      apply (hw t ht).mul
      dsimp [J,hLPressureFlux]; fun_prop
    have Cx := Cw.continuous_deriv (by norm_num)
    have dh := fun z => (Cw.differentiable (by norm_num) z).hasDerivAt
    have bound := intervalIntegral.integral_mono_on lh ((cs lhs cL).intervalIntegrable_of_Icc lh)
      ((hI.sub hE).add (Cx.intervalIntegrable l h)) (fun z hz => by
        have P := pay t ht z hz
        rw [finite_HL_pressure_flux_identity (hu t ht) ((hw t ht).differentiable (by norm_num) z)
          ((hs t ht).differentiable (by norm_num) z)] at P
        change lhs t z≤rhs t z-edge t z*J t z+deriv (fun y => w t y*J t y) z
        linarith only [P])
    have Z := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => dh z) (Cx.intervalIntegrable l h (μ:=volume))
    rw [(bx t ht).1,(bx t ht).2,zero_mul,zero_mul,sub_self] at Z
    have Add := intervalIntegral.integral_add (hI.sub hE) (Cx.intervalIntegrable l h)
    simp only [Pi.mul_apply] at Add
    change (∫ x in l..h,lhs t x)≤∫ x in l..h,rhs t x-edge t x*J t x+deriv (fun y => w t y*J t y) x at bound
    rw [Add,Z,add_zero] at bound
    exact bound
  let R := fun t z => rhs t z-edge t z*J t z
  have CR : ContinuousOn (Function.uncurry R) S := cR.sub (cE.mul cJ)
  have L := finite_HL_rectangle_integrals ab lh lhs cL
  have H := finite_HL_rectangle_integrals ab lh R CR
  change _ ≤ ∫ z,R z.1 z.2 ∂μ
  rw [L.2.2.2,H.2.2.2]
  apply intervalIntegral.integral_mono_on ab _ _ slice
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ab]; simp only [intervalIntegral.integral_of_le lh]
    exact L.1.integral_prod_left
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ab]; simp only [intervalIntegral.integral_of_le lh]
    exact H.1.integral_prod_left
end KS.Stability


