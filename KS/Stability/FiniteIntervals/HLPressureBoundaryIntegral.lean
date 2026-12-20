import KS.Stability.FiniteIntervals.HLPressureFlux
import KS.Stability.FiniteIntervals.ProtectedHLRectangleFlux
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Each real spatial slice pays only a cutoff derivative after the full
fourth- and second-order boundary terms have been grouped. -/
theorem finite_HL_pressure_boundary_integral (u w psix edge : ℝ → ℝ)
    {l h m V D ν η eps temp : ℝ} (lh : l≤h) (hu : ContDiff ℝ 3 u)
    (hw : ContDiff ℝ 1 w) (hs : ContDiff ℝ 1 psix) (he : ContinuousOn edge (Icc l h))
    (bl : w l=0) (bh : w h=0) :
    let J := fun y => hLPressureFlux u psix y m V D ν η eps temp
    (∫ x in l..h,finiteProtectedHLPressureBoundary u w psix x m V D ν η eps temp (edge x))=
      -(∫ x in l..h,edge x*J x) := by
  intro J
  have D₀ : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have first : ContDiff ℝ 2 (deriv u) := hu.deriv'
  have D₁ : ContDiff ℝ 1 (deriv u) := first.of_le (by norm_num)
  have D₂ : ContDiff ℝ 1 (iteratedDeriv 2 u) := by
    rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one]
    exact first.deriv'
  have CJ : ContDiff ℝ 1 J := by dsimp [J,hLPressureFlux]; fun_prop
  have CJW : ContDiff ℝ 1 (fun z => w z*J z) := hw.mul CJ
  have Int : IntervalIntegrable (deriv (fun z => w z*J z)) volume l h := (CJW.continuous_deriv (by norm_num)).intervalIntegrable l h
  have IntJ : IntervalIntegrable (fun x => edge x*J x) volume l h := (he.mul CJ.continuous.continuousOn).intervalIntegrable_of_Icc lh
  have Z := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x (_ : x∈uIcc l h) => (CJW.differentiable (by norm_num) x).hasDerivAt) Int
  calc _ = ∫ x in l..h, deriv (fun z => w z*J z) x-edge x*J x := by
         apply intervalIntegral.integral_congr
         intro x hx
         exact finite_HL_pressure_flux_identity hu (hw.differentiable (by norm_num) x)
           (hs.differentiable (by norm_num) x)
       _ = _ := by rw [intervalIntegral.integral_sub Int IntJ,Z,bh,bl]; ring
end KS.Stability



