import KS.Stability.DeepWings.ActualPhaseLipschitz
import KS.Stability.PhysicalSpace.FlankFourthSpatialDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- Integrate the actual minimized relative-energy inequality once on
an isolation interval. Its entrance mass is paid by one genuine
comparison profile, with the exit mass nonnegative. -/
theorem actual_deep_wing_shape_interval_payment {ι : Type*}
    (φ : H1) (realφ : star (h1ToL2 φ)=h1ToL2 φ) {a b c d W M κ : ℝ}
    (ab : a≤b) (cd : c≤d)
    (ζ : ℝ → ℝ → ℝ) (S : ι → ℝ → ℝ → ℝ) (i : ι) (K : ℝ≥0)
    (ζ₀ : ContinuousOn (ζ a) (Icc c d)) (positivity : ∀ t∈Icc a b,∀ x∈Icc c d,0≤ζ t x)
    (width : (∫ x in c..d,ζ a x)≤W)
    (init : ContinuousOn (S i a) (Icc c d))
    (ap : 0<a)
    (cap : ∀ x∈Icc c d,|physicalKSHeightSlope φ realφ a x-S i a x|≤M)
    (C err : ℝ → ℝ) (cI : IntervalIntegrable C volume a b) (eI : IntervalIntegrable err volume a b) :
    let U := physicalKSHeightSlope φ realφ
    let F := fun q t => ∫ x in c..d,ζ t x*(U t x-S q t x)^2/2
    let E := fun t => sInf (range (fun q => F q t))
    (∀ t∈Icc a b,BddBelow (range (fun q => F q t))) →
    (∀ q,LipschitzOnWith K (F q) (Icc a b)) →
    (∀ᵐ t ∂volume.restrict (Ioc a b),deriv E t+κ*C t≤err t) →
    κ*(∫ t in a..b,C t)≤M^2*W/2+(∫ t in a..b,err t) := by
  intro U F E below lip pay
  let inst : Nonempty ι := ⟨i⟩
  have act := actual_deep_wing_phase_inf_lipschitz φ realφ a b c d K ζ S below lip
  have AC := (show LipschitzOnWith K E (uIcc a b) by rwa [uIcc_of_le ab]).absolutelyContinuousOnInterval
  have ep : 0≤E b := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨q,rfl⟩
    exact intervalIntegral.integral_nonneg cd
      (fun x hx => div_nonneg (mul_nonneg (positivity b ⟨ab,le_rfl⟩ x hx) (sq_nonneg _)) (by norm_num))
  have Uc : ContinuousOn (U a) (Icc c d) := (physicalKSHeightSlope_space_contDiff_four φ realφ ap).continuous.continuousOn
  have ci : ContinuousOn (fun x => ζ a x*(U a x-S i a x)^2/2) (Icc c d) :=
    (ζ₀.mul ((Uc.sub init).pow 2)).div_const 2
  have cutI : IntervalIntegrable (ζ a) volume c d := ζ₀.intervalIntegrable_of_Icc cd
  have initB : F i a≤M^2*W/2 := by
    calc
      _ ≤ ∫ x in c..d,(M^2/2)*ζ a x := by
        apply intervalIntegral.integral_mono_on (μ:=volume) cd (ci.intervalIntegrable_of_Icc cd)
          (cutI.const_mul _)
        intro x hx
        have bnd := pow_le_pow_left₀ (abs_nonneg _) (cap x hx) 2
        rw [sq_abs] at bnd
        have H := mul_le_mul_of_nonneg_left bnd (positivity a ⟨le_rfl,ab⟩ x hx)
        linarith only [H]
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul]
        exact (mul_le_mul_of_nonneg_left width (by positivity)).trans_eq (by ring)
  have ea := (csInf_le (below a ⟨le_rfl,ab⟩) (show F i a∈range (fun q => F q a) from ⟨i,rfl⟩)).trans initB
  have balance : (∫ t in a..b,deriv E t+κ*C t)≤∫ t in a..b,err t := by
    rw [intervalIntegral.integral_of_le ab,intervalIntegral.integral_of_le ab]
    apply integral_mono_ae
    · simpa only [IntegrableOn,intervalIntegrable_iff_integrableOn_Ioc_of_le ab] using
        AC.intervalIntegrable_deriv.add (cI.const_mul κ)
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ab).mp eI
    · exact pay
  rw [intervalIntegral.integral_add AC.intervalIntegrable_deriv (cI.const_mul κ),
    AC.integral_deriv_eq_sub,intervalIntegral.integral_const_mul] at balance
  linarith only [balance,ea,ep]

end KS.Stability
